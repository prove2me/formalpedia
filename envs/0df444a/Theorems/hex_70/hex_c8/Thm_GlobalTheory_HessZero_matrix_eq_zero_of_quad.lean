-- Prove2me | Theorems.hex_70.hex_c8.Thm_GlobalTheory_HessZero_matrix_eq_zero_of_quad
-- name    : GlobalTheory.HessZero.matrix_eq_zero_of_quad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:52:53.854636+00:00
-- url     : https://prove2.me/theorems/70c8d2ba-ef8e-5f64-9ece-2e925e3d606b
-- title:
--   Hess Zero: matrix eq zero of quad
-- statement:
--   The Hess Zero construction uses the matrix eq zero of quad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHessianZeroOfLeviZero.lean#L18-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHessianZeroOfLeviZero.lean#L18-L47

import Mathlib
import Definitions.hex_39.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HessRelFnB
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfWeightLocPot
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_aa.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescentMapContinuousSurjective
import Definitions.hex_01.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralMultipleExtensionStatement
import Definitions.hex_59.hex_c2.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpaCHessComp
import Definitions.hex_9c.hex_96.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_CmpbHessAtAddConst
import Definitions.hex_61.hex_ee.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_DetUpdateColEq
import Definitions.hex_a5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHessianZeroOfLeviZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.HessZero
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y ComplexConjugate

theorem GlobalTheory.HessZero.matrix_eq_zero_of_quad {e : ℕ} (H : Matrix (Fin e) (Fin e) ℂ)
    (hq : ∀ y : Fin e → ℂ, dotProduct (star y) (Matrix.mulVec H y) = 0) : H = 0 := by sorry
