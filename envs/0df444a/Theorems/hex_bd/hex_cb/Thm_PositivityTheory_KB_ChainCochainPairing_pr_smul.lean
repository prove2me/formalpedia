-- Prove2me | Theorems.hex_bd.hex_cb.Thm_PositivityTheory_KB_ChainCochainPairing_pr_smul
-- name    : PositivityTheory.KB.ChainCochainPairing.pr_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:03.306719+00:00
-- url     : https://prove2.me/theorems/bdcb4672-e5e4-4547-ab19-e6d124495aa4
-- title:
--   Chain Cochain Pairing: pr smul
-- statement:
--   The Chain Cochain Pairing construction uses the pr smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L35-L45

import Mathlib
import Definitions.hex_45.hex_01.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_EvaluationSums_SuccAboveSuccEqCons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.ChainCochainPairing
variable {Y : Type}

theorem PositivityTheory.KB.ChainCochainPairing.pr_smul {H : Type} [Monoid H] [MulAction H Y] (h : H) (n : ℕ) (F F' : (Fin (n + 1) → Y) → ℝ)
    (hF : ∀ x, F (fun j => h • x j) = F' x) (a b : Fin n → Y) :
    pr n F (fun j => h • a j) (fun j => h • b j) = pr n F' a b := by sorry
