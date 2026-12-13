-- Prove2me | Theorems.hex_53.hex_b3.Thm_Arm64Ct_ctRun_of_treach
-- name    : Arm64Ct.ctRun_of_treach
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T20:32:35.439385+00:00
-- url     : https://prove2.me/theorems/53b39125-464a-5d46-9140-40655d02c43f
-- title:
--   A top-level constant-time contract from lockstep execution
-- statement:
--   For every kernel `k`, `CtRun Loaded (kernelProgram k) entry stop Pre secIn secOut Post` holds when, for every ghost input `p` and every pair `s` of states at `entry` that are running, loaded, not at their stop (`¬ stop (s b) (s b)`), satisfy `Pre p`, and are low-equivalent for `secIn p`, lockstep execution `TReach (kernelProgram k) (fun b => stop (s b)) s` reaches a pair of loaded states, low-equivalent for `secOut p w (s false) (S' false)` and each satisfying `Post p w` for one common ghost output `w`. Determinism of `kernelProgram k` turns the two lockstep runs into the demonic reachability and trace equivalence that `CtRun` asks for.
--
--   Part of a library of lemmas over bundle `Arm64v080Ct_Lib` and bundle `Arm64v080Ct_Contract`, for proofs of relational constant-time contracts on the AArch64 semantics (namespace `Arm64Ct`).
-- source:
--   the relational constant-time contracts of bundle Def_Arm64v080Ct_Contract (CtRun, CtCallOut, RunTo, ctTraceEquiv, LowEq), on Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a rule turning lockstep execution into a contract; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem Arm64Ct.ctRun_of_treach (k : State → State) {Loaded : State → Prop} {entry : BitVec 64}
    {stop : State → State → Prop} {P W : Type} {Pre : P → State → Prop} {secIn : P → Secrets}
    {secOut : P → W → State → State → Secrets} {Post : P → W → State → State → Prop}
    (H : ∀ p (s : Bool → State), (∀ b, (s b).pc = entry) → (∀ b, (s b).status = .Running) →
      (∀ b, Loaded (s b)) → (∀ b, ¬ stop (s b) (s b)) → (∀ b, Pre p (s b)) →
      LowEq (secIn p) (s false) (s true) →
      TReach (kernelProgram k) (fun b => stop (s b)) s (fun S' =>
        Loaded (S' false) ∧ Loaded (S' true) ∧
        ∃ w, LowEq (secOut p w (s false) (S' false)) (S' false) (S' true) ∧
          Post p w (s false) (S' false) ∧ Post p w (s true) (S' true))) :
    CtRun Loaded (kernelProgram k) entry stop Pre secIn secOut Post := by
  sorry
