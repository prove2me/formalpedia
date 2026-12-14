-- Prove2me | Theorems.hex_50.hex_7c.Thm_SimpleOmega94_speedup_ram_shell
-- name    : SimpleOmega94.speedup_ram_shell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T18:14:42.730881+00:00
-- url     : https://prove2.me/theorems/507c512e-1107-5e92-af79-545aeb20a8d5
-- title:
--   Universal Single-Clock Simulator Shell: Diagonalization, Relocation of progH3, and Trivalent Batch Evaluator
-- statement:
--   This theorem constructs the fixed word-RAM program infrastructure underlying the single-clock speed-up simulator and diagonalization argument in Section 8 (`SimpleOmega94.single_clock_speedup`). Specifically, there exist explicit program constructors `mkDiag`, `wrapSim`, `findAnchorProg`, `zeroLoopProg`, and `emitPktProg` such that:
--
--   1. **Unconditional diagonalization (`mkDiag`):** For every simulator program `Sim`, prime $p$, word size $w \ge 1$, step budget $T \ge 6$, and input tape $D : \mathbb{N} \to \{0,1\}^w$,
--      $$
--      \mathrm{ramAcceptCount}_p(\mathrm{mkDiag}(\mathrm{Sim}), T, D) \;=\; 1 + \mathrm{ramAcceptCount}_p(\mathrm{Sim}, T - 6, D) \pmod p.
--      $$
--   2. **Verified deterministic loop gadgets (`findAnchorProg`, `zeroLoopProg`, `emitPktProg`):**
--      - `findAnchorProg` (length $8$) computes the high-bit anchor $2^{w-1}$ in $4w + 2$ steps while preserving registers $r \ge 4$.
--      - `zeroLoopProg` (length $8$) zeroes a contiguous memory slice $[\mathrm{dst}, \mathrm{dst} + n)$ in $5n + 4$ steps.
--      - `emitPktProg` (length $43$) serializes a $10$-word packet into $9w$ individual bit-words at `bitPos` (advancing `bitPos` by $10w$ and incrementing the packet counter) in at most $150w$ deterministic steps.
--   3. **Full simulator shell composition (`wrapSim`):** Given any halving-pass RAM program `progH3` and an arbitrary middle program builder `mkMid` of length `midLen`, `Sim := wrapSim progH3 mkMid midLen afterMidOff` composes:
--      - **Phase 1** (tape backup to `memBound` and host-header copy to `[0, hostLen)`),
--      - **Phase 2** (3-instruction relocation of `progH3` preserving every accepting path and halting state),
--      - **Middle program** at `pc3 := 54 + 3 · progH3.length + 1`,
--      - **Phase 5** at `pc5 := pc3 + midLen` (a reusable trivalent tensor-network evaluator for any encoded $\mathcal{B} : \mathrm{TensorNet}(\mathbb{F}_p, n_{\mathrm{ext}})$ multiplying the running accumulator `acc` by $\mathcal{B}.\mathrm{eval}(\mathrm{batchA})$ in at most $6|\mathcal{E}(\mathcal{B})| + |\mathcal{V}(\mathcal{B})|(6p + 150) + 5 n_{\mathrm{ext}} + 65$ steps, zeroing `batchBuf`, and dispatching back to `pc3 + afterMidOff` or onward to `pc6`), and
--      - **Phase 6** at `pc6 := pc5 + 147` (a $\lceil \log_2 p \rceil$-bit coin-flip acceptance gadget converting the final accumulator `acc < p` into exact acceptance count $\mathrm{acc} \in \mathbb{F}_p$ in $6 \lceil \log_2 p \rceil + 15$ steps).
--
--      Whenever every accepting path of `progH3` on the initialized tape `D_in` transitions from `pc3` to a continuation halting within `remFuel` steps with acceptance count `targetVal acc`, then `Sim` halts on every coin sequence within $T_{\mathrm{Sim}} \ge 4w + 7 R_D + 7\,\mathrm{hostLen} + 36 + 3 T_{H3} + \mathrm{remFuel}$ steps and satisfies:
--      $$
--      \mathrm{ramAcceptCount}_p(\mathrm{Sim}, T_{\mathrm{Sim}}, D) \;=\; \sum_{\mathrm{acc}} \mathrm{targetVal}(\mathrm{acc}) \in \mathbb{F}_p.
--      $$
--
--   This result cleanly isolates the diagonalization wrapper, relocation of `progH3`, and trivalent batch evaluator from the cell-packing middle phases (`speedup_ram`), keeping the single-clock speed-up verification modular and fast.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 3a: Universal simulator shell — diagonalization, Phases 1/2/5/6, and core gadgets):**
Provides the reusable fixed-program infrastructure for `speedup_ram`:
1. `mkDiag`: unconditional diagonalization wrapper (`ramAcceptCount p (mkDiag Sim) T D = 1 + ramAcceptCount p Sim (T - 6) D`);
2. `findAnchorProg` (len `8`), `zeroLoopProg` (len `8`), `emitPktProg` (len `43`): verified deterministic gadgets;
3. `wrapSim`: composes Phase 1 (tape backup & host copy), Phase 2 (3-instruction relocation of `progH3`),
   an arbitrary middle program (Phases 3 & 4), Phase 5 (trivalent compressed network evaluator & batch flush),
   and Phase 6 (`k_p`-bit coin-flip acceptance gadget) into a single `RAMProgram` `Sim`. -/
theorem speedup_ram_shell :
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
    let netEncodedAt : ∀ {p w nExt : ℕ} [Fact (Nat.Prime p)],
        TensorNet (ZMod p) nExt → (ℕ → BitVec w) → ℕ → Prop :=
      fun {_ w _} _ ℬ mem B_base =>
        ∀ v : Fin ℬ.numVerts,
          let vp := B_base + 16 * v.1
          mem vp = BitVec.ofNat w (ℬ.deg v) ∧
          (∀ r : Fin (ℬ.deg v),
            match ℬ.wire v r with
            | Sum.inl e =>
              mem (vp + 1 + 2 * r.1) = 0 ∧ mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w e.1
            | Sum.inr x =>
              mem (vp + 1 + 2 * r.1) = BitVec.ofNat w 1 ∧
              mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w x.1) ∧
          (∀ m : Fin 8,
            mem (vp + 7 + m.1) = BitVec.ofNat w (ℬ.table v fun r => Nat.testBit m.1 r.1).val)
    ∃ (mkDiag : RAMProgram → RAMProgram)
      (wrapSim : RAMProgram → (ℕ → ℕ → ℕ → RAMProgram) → ℕ → ℕ → RAMProgram)
      (findAnchorProg : ℕ → RAMProgram)
      (zeroLoopProg : ℕ → RAMProgram)
      (emitPktProg : ℕ → RAMProgram),
      -- (1) Unconditional diagonalization wrapper
      (∀ (Sim : RAMProgram) (p : ℕ) [Fact (Nat.Prime p)] (w T : ℕ) (D : ℕ → BitVec w),
        1 ≤ w → 6 ≤ T →
        ramAcceptCount p (mkDiag Sim) T D = 1 + ramAcceptCount p Sim (T - 6) D) ∧
      -- (2) `findAnchorProg` (len 8)
      (∀ pc₀, (findAnchorProg pc₀).length = 8) ∧
      (∀ {w : ℕ} (_hw : 2 ≤ w) {prog : RAMProgram} {pc₀ : ℕ},
        progAt prog pc₀ (findAnchorProg pc₀) →
        ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
          ∃ regs' : Fin 8 → BitVec w,
            (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
            regs' 0 = BitVec.ofNat w (2 ^ (w - 1)) ∧
            detExec prog (4 * w + 2) st { st with pc := pc₀ + 8, regs := regs' }) ∧
      -- (3) `zeroLoopProg` (len 8)
      (∀ pc₀, (zeroLoopProg pc₀).length = 8) ∧
      (∀ {w : ℕ} (_hw : 2 ≤ w) {prog : RAMProgram} {pc₀ dst n : ℕ},
        progAt prog pc₀ (zeroLoopProg pc₀) →
        dst + n < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
          st.regs 0 = BitVec.ofNat w dst → st.regs 1 = BitVec.ofNat w n →
          ∃ regs' : Fin 8 → BitVec w,
            (∀ r : Fin 8, 4 ≤ r.1 → regs' r = st.regs r) ∧
            detExec prog (5 * n + 4) st
              { st with
                pc := pc₀ + 8
                regs := regs'
                mem := fun a => if dst ≤ a ∧ a < dst + n then 0 else st.mem a }) ∧
      -- (4) `emitPktProg` (len 43)
      (∀ pc₀, (emitPktProg pc₀).length = 43) ∧
      (∀ {w : ℕ} (_hw : 4 ≤ w) {prog : RAMProgram}
        {pc₀ SBase memBound bitPos curPkts : ℕ},
        progAt prog pc₀ (emitPktProg pc₀) →
        memBound + 19 ≤ SBase →
        SBase + 32 ≤ bitPos →
        bitPos + 10 * w < 2 ^ w →
        curPkts + 1 < 2 ^ w →
        ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
          st.regs 7 = BitVec.ofNat w SBase →
          st.mem SBase = BitVec.ofNat w memBound →
          st.mem (memBound + 7) = BitVec.ofNat w w →
          st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
          st.mem (SBase + 12) = BitVec.ofNat w bitPos →
          st.mem (SBase + 10) = BitVec.ofNat w curPkts →
          ∀ (pkt : Fin 10 → BitVec w),
            (∀ f : Fin 9, st.mem (SBase + 23 + f.1) = pkt ⟨f.1, by omega⟩) →
            ∃ steps regs', steps ≤ 150 * w ∧ regs' 7 = BitVec.ofNat w SBase ∧
              detExec prog steps st
                { st with
                  pc := pc₀ + 43
                  regs := regs'
                  mem := fun a =>
                    if a = SBase + 12 then BitVec.ofNat w (bitPos + 10 * w)
                    else if a = SBase + 10 then BitVec.ofNat w (curPkts + 1)
                    else if h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                      let d := a - bitPos
                      if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                      then BitVec.ofNat w 1 else 0
                    else st.mem a }) ∧
      -- (5) Full simulator shell composition (Phases 1 + 2 + middle + 5 + 6)
      (∀ (progH3 : RAMProgram) (mkMid : ℕ → ℕ → ℕ → RAMProgram) (midLen afterMidOff : ℕ),
        let pc3 : ℕ := 54 + 3 * progH3.length + 1
        let pc5 : ℕ := pc3 + midLen
        let pc6 : ℕ := pc5 + 147
        let Sim : RAMProgram := wrapSim progH3 mkMid midLen afterMidOff
        (mkMid pc3 pc5 pc6).length = midLen →
        ∀ (p : ℕ) [Fact (Nat.Prime p)] (w : ℕ) (_hw : 4 ≤ w) (_hp2 : 2 * p < 2 ^ w)
          (D : ℕ → BitVec w) (R_D memBound hostLen T_H3 : ℕ),
          D 0 = BitVec.ofNat w R_D →
          D 1 = BitVec.ofNat w memBound →
          D 2 = BitVec.ofNat w 20 →
          D 3 = BitVec.ofNat w hostLen →
          hostLen < memBound →
          20 + hostLen ≤ R_D →
          memBound + R_D < 2 ^ (w - 1) →
          let D_in : ℕ → BitVec w := fun a =>
            if a < hostLen then D (20 + a)
            else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
            else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
            else D a
          (∀ coins : Fin T_H3 → Bool, (ramRun progH3 D_in T_H3 coins).1.halted = true) →
          ∀ (remFuel T_Sim : ℕ),
            4 * w + 7 * R_D + 7 * hostLen + 36 + 3 * T_H3 + remFuel ≤ T_Sim →
            ∀ (targetVal : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true } → ZMod p),
              -- Middle-program contract given `progAt Sim pc3`, Phase 5 at `pc5`, and Phase 6 at `pc6`
              (progAt Sim pc3 (mkMid pc3 pc5 pc6) →
               -- Phase 5 callable spec at `pc5` (dispatches to `pc3 + afterMidOff` on `isFinal=0`, `pc6` on `isFinal=1`)
               (∀ {nExt SBase' B_ptr batchBufBase edgeBufBase acc isFinal : ℕ}
                  (ℬ : TensorNet (ZMod p) nExt),
                  ℬ.isTrivalent →
                  acc < p → isFinal ≤ 1 →
                  memBound + 19 ≤ SBase' →
                  memBound + B_ptr + 16 * ℬ.numVerts ≤ SBase' →
                  SBase' + 32 ≤ batchBufBase →
                  batchBufBase + nExt ≤ edgeBufBase →
                  edgeBufBase + ℬ.numIntEdges < 2 ^ w →
                  ∀ (batchA : Fin nExt → Bool) (st : RAMState w),
                    st.pc = pc5 → st.halted = false →
                    st.regs 7 = BitVec.ofNat w SBase' →
                    st.mem SBase' = BitVec.ofNat w memBound →
                    st.mem (SBase' + 6) = BitVec.ofNat w batchBufBase →
                    st.mem (SBase' + 7) = BitVec.ofNat w edgeBufBase →
                    st.mem (SBase' + 8) = BitVec.ofNat w acc →
                    st.mem (SBase' + 19) = BitVec.ofNat w isFinal →
                    st.mem (memBound + 11) = BitVec.ofNat w p →
                    st.mem (memBound + 13) = BitVec.ofNat w ℬ.numVerts →
                    st.mem (memBound + 14) = BitVec.ofNat w ℬ.numIntEdges →
                    st.mem (memBound + 15) = BitVec.ofNat w B_ptr →
                    st.mem (memBound + 17) = BitVec.ofNat w nExt →
                    netEncodedAt ℬ st.mem (memBound + B_ptr) →
                    (∀ x : Fin nExt, st.mem (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0) →
                    ∀ (remF : ℕ) (factor : ZMod p),
                      (∀ (acc' : ℕ) (_hacc' : acc' < p) (regs : Fin 8 → BitVec w) (mem' : ℕ → BitVec w),
                        regs 7 = BitVec.ofNat w SBase' →
                        mem' (SBase' + 8) = BitVec.ofNat w acc' →
                        (∀ x : Fin nExt, mem' (batchBufBase + x.1) = 0) →
                        (∀ a, a ≠ SBase' + 8 → a ≠ SBase' + 16 → a ≠ SBase' + 18 →
                          ¬ (batchBufBase ≤ a ∧ a < batchBufBase + nExt) →
                          ¬ (edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges) → mem' a = st.mem a) →
                        let targetPc := if isFinal = 0 then pc3 + afterMidOff else pc6
                        let stC : RAMState w := { st with pc := targetPc, regs := regs, mem := mem' }
                        haltsWithin Sim remF stC ∧ evalCount p Sim remF stC = (acc' : ZMod p) * factor) →
                      ∀ (fuel : ℕ),
                        6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * nExt + 65 + remF ≤ fuel →
                        haltsWithin Sim fuel st ∧
                        evalCount p Sim fuel st = (acc : ZMod p) * ℬ.eval batchA * factor) →
               -- Phase 6 callable spec at `pc6`
               (∀ {SBase' acc : ℕ},
                  acc < p → SBase' + 32 < 2 ^ w → memBound + 19 < 2 ^ w →
                  ∀ (st : RAMState w),
                    st.pc = pc6 → st.halted = false →
                    st.regs 7 = BitVec.ofNat w SBase' →
                    st.mem SBase' = BitVec.ofNat w memBound →
                    st.mem (SBase' + 8) = BitVec.ofNat w acc →
                    st.mem (memBound + 12) = BitVec.ofNat w (Nat.clog 2 p) →
                    ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
                      haltsWithin Sim fuel st ∧ evalCount p Sim fuel st = (acc : ZMod p)) →
               -- Every accepting path of `progH3` leads to `targetVal acc`
               ∀ (acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true })
                 (regs : Fin 8 → BitVec w) (accFlag : Bool),
                 let st3 : RAMState w :=
                   { pc := pc3, regs := regs, mem := (ramRun progH3 D_in T_H3 acc.1).1.mem,
                     halted := false, accepted := accFlag }
                 haltsWithin Sim remFuel st3 ∧ evalCount p Sim remFuel st3 = targetVal acc) →
              (∀ coins : Fin T_Sim → Bool, (ramRun Sim D T_Sim coins).1.halted = true) ∧
              ramAcceptCount p Sim T_Sim D =
                ∑ acc : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true },
                  targetVal acc) := by
  sorry

end SimpleOmega94
