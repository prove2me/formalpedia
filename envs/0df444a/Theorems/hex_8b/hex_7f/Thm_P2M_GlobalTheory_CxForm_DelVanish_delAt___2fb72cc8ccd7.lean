-- Prove2me | Theorems.hex_8b.hex_7f.Thm_P2M_GlobalTheory_CxForm_DelVanish_delAt___2fb72cc8ccd7
-- name    : P2M_GlobalTheory_CxForm_DelVanish_delAt___2fb72cc8ccd7
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:25:33.681323+00:00
-- url     : https://prove2.me/theorems/8b7ff6aa-9f58-5fe2-b31d-aabae76b360f
-- title:
--   P2 M Global Theory Cx Form Del Vanish del At   2fb72cc8ccd7: P2 M Global Theory Cx Form Del Vanish del At   2fb72cc8ccd7
-- statement:
--   The P2 M Global Theory Cx Form Del Vanish del At   2fb72cc8ccd7 construction uses the P2 M Global Theory Cx Form Del Vanish del At   2fb72cc8ccd7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelPullbackFderivFormEqZero.lean#L50-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicDelPullbackFderivFormEqZero.lean#L50-L59

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
import Definitions.hex_37.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelPullbackFderivFormEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DelVanish
variable {n : ℕ}

theorem P2M_GlobalTheory_CxForm_DelVanish_delAt___2fb72cc8ccd7 {u : V n → (Fin n ⊕ Fin n → ℂ)} {v : V n}
    (hu : ∀ i, DifferentiableAt ℝ (fun w => u w i) v) :
    delAt (fun w => ExteriorAlgebra.ι ℂ (u w)) v =
      ∑ a, dz a * ExteriorAlgebra.ι ℂ (fun i => del (fun w => u w i) v (coordVec a)) := by sorry

alias «GlobalTheory».«CxForm».«DelVanish».«delAt_ι» := P2M_GlobalTheory_CxForm_DelVanish_delAt___2fb72cc8ccd7
