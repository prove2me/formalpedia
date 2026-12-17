-- Prove2me | Theorems.hex_d7.hex_e3.Thm_GlobalTheory_GoodMetric_LinSubst_sum_prod_mul_det_rowSel
-- name    : GlobalTheory.GoodMetric.LinSubst.sum_prod_mul_det_rowSel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T22:24:29.931094+00:00
-- url     : https://prove2.me/theorems/d7e3bf00-1783-50ee-b6d2-737a332c43e2
-- title:
--   Lin Subst: sum prod mul det row Sel
-- statement:
--   The Lin Subst construction uses the sum prod mul det row Sel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffLinearSubstEqAbsDetSqMul.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffLinearSubstEqAbsDetSqMul.lean#L88-L98

import Definitions.hex_e0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultOfNotMem
import Definitions.hex_df.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffLinearSubstEqAbsDetSqMul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame
open GlobalTheory.PointChern Filter Topology
open scoped Matrix
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodMetric
variable {n : ℕ}
open GlobalTheory.GoodMetric.LinSubst

theorem GlobalTheory.GoodMetric.LinSubst.sum_prod_mul_det_rowSel (U : Matrix (Fin n) (Fin n) ℂ) :
    ∑ c : Fin n → Fin n, (∏ i, U i (c i)) * (rowSel c).det = U.det := by sorry
