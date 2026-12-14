-- Prove2me | Theorems.hex_ce.hex_8e.Thm_SimpleOmega94_speedup_ram_p4b
-- name    : SimpleOmega94.speedup_ram_p4b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T19:25:24.350226+00:00
-- url     : https://prove2.me/theorems/ce8e10d6-2661-5248-91af-ab8ac7df6837
-- title:
--   Universal Single-Clock Simulator Phase 4b: Packet Emitter for Types 1, 2, 3, and 6
-- statement:
--   This theorem constructs and verifies Phase 4b (`phase4EmitPrefixProg`, length $472$) of the universal single-clock RAM simulator in Section 8 (`SimpleOmega94.single_clock_speedup`). Given the fixed `emitPktProg` gadget (length $43$) from `SimpleOmega94.speedup_ram_shell`, `phase4EmitPrefixProg` reads cell `c`'s `(H3)` record header `(nO, nA, nI)` at pointer `cp` and deterministically serializes the prefix packet stream
--   $$
--   L_{\mathrm{pre}} \;=\; L_{\mathrm{orig}} \mathbin{+\!+} L_{\mathrm{aux}} \mathbin{+\!+} L_{\mathrm{int}}
--   $$
--   into `batchBuf` starting at `bitPos`, consisting of:
--
--   - **Type-$1$ original-vertex packets** `(1, c, q, v_q, x_q, hasD, 0, 0, 0)` for $q < n_O$, each followed when `hasD` holds ($v_q = 0$ and $x_q \cdot 2^{s_{\exp}} < R$) by $S = 2^{s_{\exp}}$ **Type-$2$ tape-word packets** carrying `D_orig (x_q · S + row)` (or $0$ if $\ge R$);
--   - **Type-$3$ auxiliary-occurrence packets** `(3, c, a, auxT a, 0, 0, 0, 0, 0)` for $a < n_A$;
--   - **Type-$6$ internal-bundle declaration packets** `(6, c, b, intW b, 0, 0, 0, 0, 0)` for $b < n_I$.
--
--   The routine terminates at `pcEmit + 472` in at most $(150 w + 85)\,|L_{\mathrm{pre}}| + 110$ deterministic steps, advances `curPkts` by $|L_{\mathrm{pre}}|$ and `bitPos` by $10 w \cdot |L_{\mathrm{pre}}|$, writes the exact serialized bits (`emitListMem bitPos L_pre`) into `batchBuf`, leaves the record cursor `curPtr = cp + 4 + 2 nO + nA + nI`, internal-width table base `intWBase = cp + 4 + 2 nO + nA`, and `pkt[1] = c` positioned for Phase 4c (`speedup_ram_p4c`), and preserves all memory outside `batchBuf` and cell temporaries.

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Mathlib.Data.Nat.Log

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94

/-- **Section 8 (Step 3d: Simulator Phase 4b — cell packet emitter prefix for Types 1, 2, 3, 6):**
Given the fixed `emitPktProg` gadget (len `43`) from `speedup_ram_shell`, constructs the fixed
`472`-instruction `phase4EmitPrefixProg` that initializes the cell record cursor and emits all
Type-1 (original bucket), Type-2 (tape words), Type-3 (auxiliary type), and Type-6 (internal
bundle width) packets for cell `c` into `batchBuf`, advancing `curPkts` and `bitPos` and
leaving `curPtr`, `intWBase`, and `pkt[1] = c` ready for the Phase 4c attachment emitter. -/
theorem speedup_ram_p4b :
    let progAt : RAMProgram → ℕ → RAMProgram → Prop := fun prog pc₀ sub =>
      ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]
    let detExec : ∀ {w : ℕ}, RAMProgram → ℕ → RAMState w → RAMState w → Prop :=
      fun {w} prog k =>
        Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
          (fun s₁ s₂ => s₁ = s₂)
          (fun _ ih s₁ s₂ =>
            s₁.halted = false ∧
            (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
            ih (ramStep prog s₁ false).1 s₂) k
    let mkPkt : (w : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
      fun w a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
        match f.1 with
        | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
        | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
        | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0
    let isCellTemp : ℕ → ℕ → Prop := fun SBase a =>
      a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)
    let emitListMem : ∀ {w : ℕ}, ℕ → List (Fin 10 → BitVec w) → (ℕ → BitVec w) → (ℕ → BitVec w) :=
      fun {w} bitPos L m a =>
        if _h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
          let d := a - bitPos
          let k := d / (10 * w)
          let rem := d % (10 * w)
          if _h9 : rem < 9 * w then
            if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
            then BitVec.ofNat w 1 else 0
          else m a
        else m a
    ∃ phase4EmitPrefixProg : (ℕ → RAMProgram) → ℕ → RAMProgram,
      (∀ (emitPktProg : ℕ → RAMProgram),
        (∀ pc, (emitPktProg pc).length = 43) →
        ∀ pcEmit, (phase4EmitPrefixProg emitPktProg pcEmit).length = 472) ∧
      (∀ {w : ℕ} (_hw : 4 ≤ w)
        {emitPktProg : ℕ → RAMProgram},
        (∀ pc, (emitPktProg pc).length = 43) →
        (∀ {prog : RAMProgram} {pc₀ SBase memBound bitPos curPkts : ℕ},
          progAt prog pc₀ (emitPktProg pc₀) →
          memBound + 19 ≤ SBase → SBase + 32 ≤ bitPos → bitPos + 10 * w < 2 ^ w → curPkts + 1 < 2 ^ w →
          ∀ (st : RAMState w), st.pc = pc₀ → st.halted = false →
            st.regs 7 = BitVec.ofNat w SBase → st.mem SBase = BitVec.ofNat w memBound →
            st.mem (memBound + 7) = BitVec.ofNat w w → st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
            st.mem (SBase + 12) = BitVec.ofNat w bitPos → st.mem (SBase + 10) = BitVec.ofNat w curPkts →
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
                      else if _h : bitPos ≤ a ∧ a < bitPos + 9 * w then
                        let d := a - bitPos
                        if (pkt ⟨d / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (d % w)
                        then BitVec.ofNat w 1 else 0
                      else st.mem a }) →
        ∀ {prog : RAMProgram} {pcEmit SBase memBound s_exp ν R R_D cp nO nA nI c curPkts bitPos : ℕ},
          s_exp < ν → ν < w → R_D ≤ R →
          ∀ (D_orig : ℕ → BitVec w)
            (origV origX : Fin nO → ℕ) (auxT : Fin nA → ℕ) (intW : Fin nI → ℕ),
            (∀ q : Fin nO, origV q < 2 ^ w) →
            (∀ q : Fin nO, origX q < 2 ^ (ν - s_exp)) →
            progAt prog pcEmit (phase4EmitPrefixProg emitPktProg pcEmit) →
            memBound + 19 ≤ SBase → memBound + R_D ≤ SBase →
            cp + 4 + 2 * nO + nA + nI ≤ memBound → SBase + 32 ≤ bitPos →
            ∀ (st : RAMState w), st.pc = pcEmit → st.halted = false →
              st.regs 7 = BitVec.ofNat w SBase →
              st.mem SBase = BitVec.ofNat w memBound →
              st.mem (memBound + 0) = BitVec.ofNat w R_D →
              st.mem (memBound + 4) = BitVec.ofNat w s_exp →
              st.mem (memBound + 5) = BitVec.ofNat w (2 ^ s_exp) →
              st.mem (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)) →
              st.mem (memBound + 7) = BitVec.ofNat w w →
              st.mem (memBound + 18) = BitVec.ofNat w (w - 1) →
              (∀ a, a < R_D → st.mem (memBound + a) = D_orig a) →
              (∀ a, R_D ≤ a → D_orig a = 0) →
              st.mem (cp + 0) = BitVec.ofNat w nO →
              st.mem (cp + 1) = BitVec.ofNat w nA →
              st.mem (cp + 2) = BitVec.ofNat w nI →
              (∀ q : Fin nO,
                st.mem (cp + 4 + 2 * q.1) = BitVec.ofNat w (origV q) ∧
                st.mem (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (origX q)) →
              (∀ a : Fin nA, st.mem (cp + 4 + 2 * nO + a.1) = BitVec.ofNat w (auxT a)) →
              (∀ b : Fin nI, st.mem (cp + 4 + 2 * nO + nA + b.1) = BitVec.ofNat w (intW b)) →
              st.mem (SBase + 10) = BitVec.ofNat w curPkts →
              st.mem (SBase + 12) = BitVec.ofNat w bitPos →
              st.mem (SBase + 13) = BitVec.ofNat w c →
              st.mem (SBase + 14) = BitVec.ofNat w cp →
              let S := 2 ^ s_exp
              let L_orig : List (Fin 10 → BitVec w) := (List.ofFn fun q : Fin nO =>
                let hasD : Bool := decide (origV q = 0 ∧ origX q * S < R)
                mkPkt w 1 c q.1 (origV q) (origX q) (if hasD then 1 else 0) 0 0 0 ::
                  if hasD then List.ofFn fun row : Fin S =>
                    mkPkt w 2 0 0 0 0 0 0 0
                      (if origX q * S + row.1 < R then D_orig (origX q * S + row.1) else 0)
                  else []).flatten
              let L_aux : List (Fin 10 → BitVec w) :=
                List.ofFn fun a : Fin nA => mkPkt w 3 c a.1 (auxT a) 0 0 0 0 0
              let L_int : List (Fin 10 → BitVec w) :=
                List.ofFn fun b : Fin nI => mkPkt w 6 c b.1 (intW b) 0 0 0 0 0
              let L_pre : List (Fin 10 → BitVec w) := L_orig ++ L_aux ++ L_int
              bitPos + L_pre.length * (10 * w) < 2 ^ w → curPkts + L_pre.length < 2 ^ w →
              ∃ steps r' m',
                steps ≤ (150 * w + 85) * L_pre.length + 110 ∧
                r' 7 = BitVec.ofNat w SBase ∧
                m' (SBase + 10) = BitVec.ofNat w (curPkts + L_pre.length) ∧
                m' (SBase + 12) = BitVec.ofNat w (bitPos + L_pre.length * (10 * w)) ∧
                m' (SBase + 20) = BitVec.ofNat w (cp + 4 + 2 * nO + nA + nI) ∧
                m' (SBase + 21) = BitVec.ofNat w (cp + 4 + 2 * nO + nA) ∧
                m' (SBase + 24) = BitVec.ofNat w c ∧
                (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a →
                  m' a = emitListMem bitPos L_pre st.mem a) ∧
                detExec prog steps st { st with pc := pcEmit + 472, regs := r', mem := m' }) := by
  sorry

end SimpleOmega94
