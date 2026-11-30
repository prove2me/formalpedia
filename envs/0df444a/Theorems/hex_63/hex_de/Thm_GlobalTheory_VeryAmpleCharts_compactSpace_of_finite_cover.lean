-- Prove2me | Theorems.hex_63.hex_de.Thm_GlobalTheory_VeryAmpleCharts_compactSpace_of_finite_cover
-- name    : GlobalTheory.VeryAmpleCharts.compactSpace_of_finite_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:36:22.050891+00:00
-- url     : https://prove2.me/theorems/63de1f82-437f-4604-9580-2a827dca7ff9
-- title:
--   Very Ample Charts: compact Space of finite cover
-- statement:
--   The Very Ample Charts construction uses the compact Space of finite cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/VeryAmpleCompactQuasiSeparatedAffineCharts.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/VeryAmpleCompactQuasiSeparatedAffineCharts.lean#L40-L44

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineCharts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.VeryAmpleCharts
variable {Y : Scheme.{0}} {H : LB Y}

theorem GlobalTheory.VeryAmpleCharts.compactSpace_of_finite_cover {κ : Type} [Finite κ] (D : κ → Y.Opens)
    (hc : ⨆ i, D i = ⊤) (ha : ∀ i, IsAffineOpen (D i)) : CompactSpace Y := by sorry
