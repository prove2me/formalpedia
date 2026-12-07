-- Prove2me | Theorems.hex_b8.hex_d5.Thm_P2M_GlobalTheory_CxForm_differentiableAt_repr_map_toLin__283bdf050552
-- name    : P2M_GlobalTheory_CxForm_differentiableAt_repr_map_toLin__283bdf050552
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T19:23:13.663052+00:00
-- url     : https://prove2.me/theorems/b8d5ad4e-a12a-5fa1-b16c-372a4c77441e
-- title:
--   P2 M Global Theory Cx Form differentiable At repr map to Lin  283bdf050552: P2 M Global Theory Cx Form differentiable At repr map to Lin  283bdf050552
-- statement:
--   The P2 M Global Theory Cx Form differentiable At repr map to Lin  283bdf050552 construction uses the P2 M Global Theory Cx Form differentiable At repr map to Lin  283bdf050552 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtReprPullbackHolomorphicFderiv.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtReprPullbackHolomorphicFderiv.lean#L20-L46

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
import Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
open GlobalTheory GlobalTheory.CxForm
variable {n : ℕ}

theorem P2M_GlobalTheory_CxForm_differentiableAt_repr_map_toLin__283bdf050552 {M : V n → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ} {v : V n}
    (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) v) (γ : Alt n) (S : Finset (Fin (n + n))) :
    DifferentiableAt ℝ (fun w => (bas n).repr (ExteriorAlgebra.map (Matrix.toLin' (M w)) γ) S) v := by sorry

alias «GlobalTheory».«CxForm».«differentiableAt_repr_map_toLin'» := P2M_GlobalTheory_CxForm_differentiableAt_repr_map_toLin__283bdf050552
