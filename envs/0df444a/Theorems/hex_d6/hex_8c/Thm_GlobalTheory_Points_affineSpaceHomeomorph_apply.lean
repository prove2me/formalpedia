-- Prove2me | Theorems.hex_d6.hex_8c.Thm_GlobalTheory_Points_affineSpaceHomeomorph_apply
-- name    : GlobalTheory.Points.affineSpaceHomeomorph_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:56:16.769436+00:00
-- url     : https://prove2.me/theorems/d68c9e66-fad8-5542-9800-654dcb74a2af
-- title:
--   Points: affine Space Homeomorph apply
-- statement:
--   The Points construction uses the affine Space Homeomorph apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L834-L836
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L834-L836

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R C : Type} [CommRing R] [CommRing C] [Algebra R C] (A : Type) [CommRing A] [Algebra R A]
variable [TopologicalSpace C] [IsTopologicalRing C] [IsLocalRing C] [IsOpenUnits C]

theorem GlobalTheory.Points.affineSpaceHomeomorph_apply {t : Sp C ⟶ Sp R} (ht : t = spMap (algebraMap R C)) (σ : Type)
    (x : PtsOver (spMap (algebraMap R (MvPolynomial σ R))) t) (i : σ) :
    affineSpaceHomeomorph ht σ x i = ptsOverEquivAlgHom _ ht x (MvPolynomial.X i) := by sorry
