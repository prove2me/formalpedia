-- Prove2me | Theorems.hex_a8.hex_2c.Thm_GlobalTheory_LieMetConj_spMap_dual_conj_conj
-- name    : GlobalTheory.LieMetConj.spMap_dual_conj_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:52:26.310419+00:00
-- url     : https://prove2.me/theorems/a82c02f3-55de-58d1-afdd-c6ccb62825eb
-- title:
--   Lie Met Conj: sp Map dual conj conj
-- statement:
--   The Lie Met Conj construction uses the sp Map dual conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjCompatibleLieMetric.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjCompatibleLieMetric.lean#L24-L27

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_40.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsChartOfIsLocalRing
import Definitions.hex_b5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryOfFrameNormConj
import Definitions.hex_b5.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLieMetricOfT2
import Definitions.hex_af.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageChartsStatement
import Definitions.hex_3f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjCompatibleLieMetric
import Theorems.hex_a3.hex_f0.Thm_GlobalTheory_FlagMod_tanPull_actR
import Theorems.hex_11.hex_27.Thm_GlobalTheory_FlagMod_tanPull_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open GlobalTheory.FlagMod (tanPull tanPull_left tanPull_actR)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieMetConj

theorem GlobalTheory.LieMetConj.spMap_dual_conj_conj :
    spMap (dualMap (starRingEnd ℂ)) ≫ spMap (dualMap (starRingEnd ℂ)) = 𝟙 _ := by sorry
