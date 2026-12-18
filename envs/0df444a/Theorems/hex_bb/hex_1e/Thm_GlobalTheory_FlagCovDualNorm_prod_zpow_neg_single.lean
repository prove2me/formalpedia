-- Prove2me | Theorems.hex_bb.hex_1e.Thm_GlobalTheory_FlagCovDualNorm_prod_zpow_neg_single
-- name    : GlobalTheory.FlagCovDualNorm.prod_zpow_neg_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:35:17.332739+00:00
-- url     : https://prove2.me/theorems/bb1e5a55-434a-5ec0-9796-5a670aeec211
-- title:
--   Flag Cov Dual Norm: prod zpow neg single
-- statement:
--   The Flag Cov Dual Norm construction uses the prod zpow neg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieGenericEigenMetricBound.lean#L192-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieGenericEigenMetricBound.lean#L192-L194

import Mathlib
import Definitions.hex_d2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseIff
import Definitions.hex_c5.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieBaseAt
import Definitions.hex_f8.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticBundleGenericFibreData
import Definitions.hex_5b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetQuotGramRe
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_46.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSqInverseTransposeRev
import Definitions.hex_42.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieGenericEigenMetricBound
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCovDualNorm
open GlobalTheory.FlagCovDivCore GlobalTheory.GradedNorm

theorem GlobalTheory.FlagCovDualNorm.prod_zpow_neg_single {ι G : Type} [Fintype ι] [DivisionCommMonoid G] (f : ι → G) {n : ι → ℤ} (z : ι)
    (h1 : n z = -1) (h0 : ∀ w, w ≠ z → n w = 0) : ∏ w, f w ^ n w = (f z)⁻¹ := by sorry
