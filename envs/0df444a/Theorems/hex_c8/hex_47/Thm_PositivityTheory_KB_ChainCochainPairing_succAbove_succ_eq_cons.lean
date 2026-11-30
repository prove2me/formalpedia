-- Prove2me | Theorems.hex_c8.hex_47.Thm_PositivityTheory_KB_ChainCochainPairing_succAbove_succ_eq_cons
-- name    : PositivityTheory.KB.ChainCochainPairing.succAbove_succ_eq_cons
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:34:26.950323+00:00
-- url     : https://prove2.me/theorems/c847523e-f75d-5237-9299-ef7d523f17fb
-- title:
--   Chain Cochain Pairing: succ Above succ eq cons
-- statement:
--   The Chain Cochain Pairing construction uses the succ Above succ eq cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L53-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/EvaluationSums/SuccAboveSuccEqCons.lean#L53-L57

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

theorem PositivityTheory.KB.ChainCochainPairing.succAbove_succ_eq_cons {n : ℕ} (a : Fin (n + 2) → Y) (i : Fin (n + 1)) :
    (fun j : Fin (n + 1) => a ((Fin.succ i).succAbove j)) =
      Fin.cons (a 0) fun j => Fin.tail a (i.succAbove j) := by sorry
