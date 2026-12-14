-- Prove2me | Theorems.hex_b5.hex_3c.Thm_SimpleOmega94_speedup_ram_p3
-- name    : SimpleOmega94.speedup_ram_p3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:37:28.784825+00:00
-- url     : https://prove2.me/theorems/b53c2100-b857-5c29-bde9-e7f8d3bfe70d
-- title:
--   Universal Single-Clock Simulator Phase 3: Scratchpad Recovery and Word-Packed ζ Guessing
-- statement:
--   This theorem constructs and verifies Phase 3 (`phase3Prog`, length $186$) of the universal single-clock RAM simulator in Section 8 (`SimpleOmega94.single_clock_speedup`). Given the deterministic `findAnchorProg` (length $8$) and `zeroLoopProg` (length $8$) gadgets from `SimpleOmega94.speedup_ram_shell`, `phase3Prog` executes starting at program counter `pc3` after `progH3` accepts:
--
--   1. recovers `memBound` from the anchor address $2^{w-1}$ and `SBase` from `memBound + 16`, storing the `(H3)` output header pointers (`numCells`, `numOuter`, `outerWPtr`, `cellRecPtr`) into the scratchpad at `SBase`;
--   2. loops over all outer bundles $b \in \mathrm{Fin}\,\mathrm{numOuter}$ of width $\mathrm{outerW}(b)$, recording prefix word offsets $\mathrm{outerWordOff}(b) = \sum_{i < b} \lceil \mathrm{outerW}(i) / w \rceil$ at `SBase + 32 + b` and nondeterministically guessing every outer-bundle bit $\zeta(b, \cdot) \in \{0, 1\}$, packing each bundle LSB-first into $w$-bit words (`sliceWord`) stored contiguously in `ζBuf` starting at `ζBufBase := SBase + 32 + numOuter`;
--   3. sets `batchBufBase := ζBufBase + outerWordOff(numOuter)` and `edgeBufBase := batchBufBase + nExt`, zeroes `batchBuf[0 .. nExt - 1]`, initializes the Phase 4 accumulator `acc := 1` and chunk cursors, and preserves all memory below `SBase`.
--
--   Whenever every continuation from `pc3 + 186` holding a valid packed assignment $\zeta$ halts within `remFuel` steps with acceptance count $\mathrm{val}(\zeta) \in \mathbb{F}_p$, then `phase3Prog` halts within
--   $$
--   4w + 40\,\mathrm{numOuter} + 50\!\sum_{b=0}^{\mathrm{numOuter}-1} \mathrm{outerW}(b) + 5\,n_{\mathrm{ext}} + 110 + \mathrm{remFuel}
--   $$
--   steps and satisfies the exact summation identity:
--   $$
--   \mathrm{evalCount}_p(\mathrm{prog}, \mathrm{fuel}, \mathrm{st}) \;=\; \sum_{\zeta : \prod_b (\mathrm{Fin}(\mathrm{outerW}\,b) \to \{0,1\})} \mathrm{val}(\zeta) \in \mathbb{F}_p.
--   $$
--
--   Separating Phase 3 cleanly from Phase 4 (`speedup_ram`) isolates the nondeterministic outer-bundle bit-guessing and word-packing induction into a fast, reusable component.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 3b: Simulator Phase 3 — scratchpad recovery, `(H3)` pointer setup, packed `ζ` guessing, and `batchBuf` zeroing):**
Given the fixed `findAnchorProg` (len `8`) and `zeroLoopProg` (len `8`) gadgets from `speedup_ram_shell`,
constructs the fixed `186`-instruction `phase3Prog` that recovers `memBound` and `SBase`, reads the `(H3)`
output header pointers, guesses all outer-bundle assignments `ζ` packed LSB-first into `w`-bit words in
`ζBuf` with prefix word offsets in `SBase + 32 .. SBase + 32 + numOuter - 1`, zeroes `batchBuf[0 .. nExt - 1]`,
and initializes the Phase 4 scratchpad registers at `pc3 + 186`. -/
theorem speedup_ram_p3 :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let evalCount : ∀ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ}, RAMProgram → ℕ → RAMState w → ZMod p :=
      fun p _ {w} prog n =>
        Nat.rec (motive := fun _ => RAMState w → ZMod p)
          (fun st => if st.halted && st.accepted then 1 else 0)
          (fun _ ih st =>
            if st.halted then (if st.accepted then 1 else 0)
            else
              match prog[st.pc]? with
              | some (.guessBit _) =>
                ih (ramStep prog st false).1 + ih (ramStep prog st true).1
              | _ =>
                ih (ramStep prog st false).1) n
    let haltsWithin : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → Prop :=
      fun {w} prog n =>
        Nat.rec (motive := fun _ => RAMState w → Prop)
          (fun st => st.halted = true)
          (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (ramStep prog st c).1) n
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    let outerNumWords : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → Fin nO → ℕ :=
      fun w {_} outerW b => (outerW b + w - 1) / w
    let outerWordOff : (w : ℕ) → {nO : ℕ} → (Fin nO → ℕ) → ℕ → ℕ :=
      fun w {_} outerW k => ∑ i : Fin _, if i.1 < k then outerNumWords w outerW i else 0
    let sliceWord : ∀ {w aw : ℕ}, (Fin aw → Bool) → ℕ → BitVec w :=
      fun {w aw} v s =>
        let subLen := min w (aw - s * w)
        BitVec.ofNat w (∑ off : Fin subLen,
          if hoff : s * w + off.1 < aw then if v ⟨s * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0)
    ∃ (phase3Prog : (ℕ → RAMProgram) → (ℕ → RAMProgram) → ℕ → RAMProgram),
      (∀ (findAnchorProg zeroLoopProg : ℕ → RAMProgram),
        (∀ pc, (findAnchorProg pc).length = 8) →
        (∀ pc, (zeroLoopProg pc).length = 8) →
        ∀ pc3, (phase3Prog findAnchorProg zeroLoopProg pc3).length = 186) ∧
      (∀ (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (_hw : 4 ≤ w)
        {findAnchorProg zeroLoopProg : ℕ → RAMProgram},
        (∀ pc, (findAnchorProg pc).length = 8) →
        (∀ {prog : RAMProgram} {pc₀ : ℕ}, progAt prog pc₀ (findAnchorProg pc₀) →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            ∃ regs' : Fin 8 → BitVec w,
              (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
              regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
              detExec prog (4 * w + 2) st { st with pc := pc₀ + 8, regs := regs' }) →
        (∀ pc, (zeroLoopProg pc).length = 8) →
        (∀ {prog : RAMProgram} {pc₀ dst n : ℕ}, progAt prog pc₀ (zeroLoopProg pc₀) →
          dst + n < 2 ^ w →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            st.regs 0 = BitVec.ofNat w dst → st.regs 1 = BitVec.ofNat w n →
            ∃ regs' : Fin 8 → BitVec w,
              (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
              detExec prog (5 * n + 4) st
                { st with
                  pc := pc₀ + 8
                  regs := regs'
                  mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a }) →
        ∀ {prog : RAMProgram} {pc3 memBound SBase outPtr numCells numOuter outerWPtr cellRecPtr nExt : ℕ}
          (outerW : Fin numOuter → ℕ),
          progAt prog pc3 (phase3Prog findAnchorProg zeroLoopProg pc3) →
          outPtr + 6 ≤ memBound → outerWPtr + numOuter ≤ memBound →
          memBound + 19 ≤ SBase →
          SBase + 32 + numOuter + (∑ b : Fin numOuter, outerW b) + nExt < 2 ^ (w - 1) →
          ∀ (st : RAMState w), st.pc = pc3 → st.halted = false →
            st.mem (2 ^ (w - 1)) = BitVec.ofNat w memBound →
            st.mem (memBound + 16) = BitVec.ofNat w SBase →
            st.mem (memBound + 7) = BitVec.ofNat w w →
            st.mem (memBound + 17) = BitVec.ofNat w nExt →
            st.mem 0 = BitVec.ofNat w outPtr →
            st.mem (outPtr + 0) = BitVec.ofNat w numCells →
            st.mem (outPtr + 1) = BitVec.ofNat w numOuter →
            st.mem (outPtr + 4) = BitVec.ofNat w outerWPtr →
            st.mem (outPtr + 5) = BitVec.ofNat w cellRecPtr →
            (∀ b : Fin numOuter, st.mem (outerWPtr + b.1) = BitVec.ofNat w (outerW b)) →
            ∀ (remFuel : ℕ) (val : ((b : Fin numOuter) → Fin (outerW b) → Bool) → ZMod p),
              (∀ (ζ : (b : Fin numOuter) → Fin (outerW b) → Bool)
                (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
                let ζBufBase := SBase + 32 + numOuter
                let batchBufBase := ζBufBase + outerWordOff w outerW numOuter
                let edgeBufBase := batchBufBase + nExt
                regs 7 = BitVec.ofNat w SBase →
                mem' (SBase + 0) = BitVec.ofNat w memBound →
                mem' (SBase + 1) = BitVec.ofNat w numCells →
                mem' (SBase + 2) = BitVec.ofNat w numOuter →
                mem' (SBase + 3) = BitVec.ofNat w outerWPtr →
                mem' (SBase + 4) = BitVec.ofNat w cellRecPtr →
                mem' (SBase + 5) = BitVec.ofNat w ζBufBase →
                mem' (SBase + 6) = BitVec.ofNat w batchBufBase →
                mem' (SBase + 7) = BitVec.ofNat w edgeBufBase →
                mem' (SBase + 8) = BitVec.ofNat w 1 →
                mem' (SBase + 9) = BitVec.ofNat w 0 →
                mem' (SBase + 10) = BitVec.ofNat w 0 →
                mem' (SBase + 11) = BitVec.ofNat w batchBufBase →
                mem' (SBase + 12) = BitVec.ofNat w batchBufBase →
                mem' (SBase + 13) = BitVec.ofNat w 0 →
                (∀ b : Fin numOuter,
                  mem' (SBase + 32 + b.1) = BitVec.ofNat w (outerWordOff w outerW b.1)) →
                (∀ (b : Fin numOuter) (s : Fin (outerNumWords w outerW b)),
                  mem' (ζBufBase + outerWordOff w outerW b.1 + s.1) = sliceWord (ζ b) s.1) →
                (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
                (∀ a, a < SBase → mem' a = st.mem a) →
                let stC : RAMState w := { st with pc := pc3 + 186, regs := regs, mem := mem' }
                haltsWithin prog remFuel stC ∧ evalCount p prog remFuel stC = val ζ) →
              ∀ (fuel : ℕ),
                4 * w + 40 * numOuter + 50 * (∑ b : Fin numOuter, outerW b) + 5 * nExt + 110 + remFuel ≤ fuel →
                haltsWithin prog fuel st ∧
                evalCount p prog fuel st = ∑ ζ : (b : Fin numOuter) → Fin (outerW b) → Bool, val ζ) := by
  sorry

end SimpleOmega94
