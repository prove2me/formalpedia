-- Prove2me | Theorems.hex_54.hex_97.Thm_PositivityTheory_KB_ChainCochainPairing_pr_sub
-- name    : PositivityTheory.KB.ChainCochainPairing.pr_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:34:54.388354+00:00
-- url     : https://prove2.me/theorems/54975a29-3c8f-44cb-b099-f515d9aa7330
-- title:
--   Chain Cochain Pairing: pr sub
-- statement:
--   The Chain Cochain Pairing construction uses the pr sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L16-L23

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

theorem PositivityTheory.KB.ChainCochainPairing.pr_sub (n : ℕ) (F F' : (Fin (n + 1) → Y) → ℝ) (a b : Fin n → Y) :
    pr n (fun x => F x - F' x) a b = pr n F a b - pr n F' a b := by sorry
