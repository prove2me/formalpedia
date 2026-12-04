-- Prove2me | Theorems.hex_95.hex_aa.Thm_GlobalTheory_ZH_GradedCharts_split_pull_of_comp
-- name    : GlobalTheory.ZH.GradedCharts.split_pull_of_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:54:07.778937+00:00
-- url     : https://prove2.me/theorems/95aa93e8-4960-5c2a-be88-ca5a60931979
-- title:
--   Graded Charts: split pull of comp
-- statement:
--   The Graded Charts construction uses the split pull of comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LeOfClosedPoints.lean#L193-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/LeOfClosedPoints.lean#L193-L198

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {S : Scheme.{0}} {H H' : Over S} [GrpObj H] [GrpObj H'] (e : H ≅ H') [IsMonHom e.hom]
  {X : Type} [AddCommGroup X] (i : splitTorus S X ⟶ H')

theorem GlobalTheory.ZH.GradedCharts.split_pull_of_comp {Z : Scheme.{0}} (C : Charts Z) (h : H.left ⟶ Z) (φ : H'.left ⟶ Z) [IsAffineHom h]
    [IsAffineHom φ] (hφ : e.hom.left ≫ φ = h) {d : ℕ} {c : Fin d → C.Cl} (hs : (C.pull φ).Split c) :
    (C.pull h).Split c := by sorry
