-- Prove2me | Theorems.hex_76.hex_4c.Thm_GlobalTheory_T_taylor_coord_and_taylor_eval_of_prod_eq_zero
-- name    : GlobalTheory.T.taylor_coord_and_taylor_eval_of_prod_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:52:07.786022+00:00
-- url     : https://prove2.me/theorems/764c2c9a-b794-5359-94ca-8f6aee7d0a39
-- title:
--   T: taylor coord and taylor eval of prod eq zero
-- statement:
--   The T construction uses the taylor coord and taylor eval of prod eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorCoordAndEvalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TaylorCoordAndEvalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_0b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorCoordAndEval
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_74.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_MemAnalyticAtZeroOfEventuallyDifferentiableAt
import Definitions.hex_02.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConstantCoeffDpolyOfAdditiveTaylorPts
import Definitions.hex_5a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorCoordAndEvalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.taylor_coord_and_taylor_eval_of_prod_eq_zero : ∀ {I : Type} [Fintype I] [DecidableEq I] {D : Type} [CommRing D] [Algebra ℂ D] (N : ℕ) (t : I → D), (∀ s : Fin (N + 1) → I, ∏ a, t (s a) = 0) → (∀ i, GlobalTheory.PeriodFamily.taylor N t (fun z ↦ z i) = t i) ∧ ∀ P : MvPolynomial I ℂ, GlobalTheory.PeriodFamily.taylor N t (fun z ↦ MvPolynomial.eval z P) = MvPolynomial.aeval t P := by sorry
