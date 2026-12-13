-- Prove2me | Theorems.hex_56.hex_57.Thm_Arm64Ct_treach_step
-- name    : Arm64Ct.treach_step
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:33:20.640111+00:00
-- url     : https://prove2.me/theorems/5657512d-61db-5920-ba84-eaa75d3a9452
-- title:
--   One lockstep instruction step of two runs of the same code
-- statement:
--   Lockstep execution of the pair `S` reduces to that of the pair after one instruction, when both runs execute the same instruction with the same effects. Precisely: suppose the code `code` of length `len` sits at a 4-byte-aligned `base` without wrapping, both states hold it, are running and have `PSTATE.DIT` set (`GoodAt base code len S`), both program counters equal `base + o` for an offset `o` that is a multiple of 4 with `o + 4 ≤ len`, the word there decodes to an instruction `i` other than `svc #0` (`.system false 0#16`), neither state satisfies its stop, `execInstPure i` maps each `S b` to `f b (S b)`, the instruction's effects (`instEffects`) from each `S b` are the same list `eff`, and `Clean eff`. Then `TReach prog St (fun b => f b (S b)) Q` implies `TReach prog St S Q`.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about code in memory and lockstep execution; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.treach_step {prog : Program} {St : Bool → State → Prop} {S : Bool → State}
    {Q : (Bool → State) → Prop} {base : BitVec 64} {code : Nat → BitVec 8} {len : Nat}
    (hal : base.toNat % 4 = 0) (hlen : base.toNat + len ≤ 2 ^ 64)
    (pcv : BitVec 64) (o : Nat) (i : Instr) (eff : List Effect) (f : Bool → State → State)
    (hdec : decode (codeWord code o) = some i) (ha : pcv = base + BitVec.ofNat 64 o)
    (ho : o + 4 ≤ len) (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hg : GoodAt base code len S) (hpc : ∀ b, (S b).pc = pcv) (hns : ∀ b, ¬ St b (S b))
    (hx : ∀ b, execInstPure i (S b) = f b (S b))
    (he : ∀ b, instEffects (S b) (f b (S b)) i = eff) (hc : Clean eff)
    (h : TReach prog St (fun b => f b (S b)) Q) : TReach prog St S Q := by sorry
