-- Prove2me | Theorems.hex_a7.hex_2f.Thm_GlobalTheory_ConstModel_IsComp_isPullGtF
-- name    : GlobalTheory.ConstModel.IsComp.isPullGtF
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:06:40.157577+00:00
-- url     : https://prove2.me/theorems/a72ff8eb-a8ce-51cf-ae80-144455e240c5
-- title:
--   Is Comp: is Pull Gt F
-- statement:
--   The Is Comp construction uses the is Pull Gt F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GtTanRIffVanishes.lean#L92-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/GtTanRIffVanishes.lean#L92-L114

import Mathlib
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_FinLocalCutAt
import Definitions.hex_79.hex_17.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNeZeroIff
import Definitions.hex_6e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsGtPtGenRelRField
import Definitions.hex_46.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullDegOfVal
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_b0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtTanRIffVanishes
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstModel
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
  Formalism.L2.Pj.QAt
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' R'' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [CommRing R''] [IsDomain R'']
  {f : R →+* R'} {f' : R' →+* R''} {D : DegPre R} {D' : DegPre R'} {D'' : DegPre R''}
open GlobalTheory.ConstModel.IsComp
variable {p : IsPullDeg f D D'} {q : IsPullDeg f' D' D''} {r : IsPullDeg (f'.comp f) D D''} (C : IsComp p q r)
include C

theorem GlobalTheory.ConstModel.IsComp.isPullGtF {F : Type} [Field F] [Algebra (FractionRing R) F] [Algebra (FractionRing R') F]
    [Algebra (FractionRing R'') F] (hF : Compat (f'.comp f) F) (hF' : Compat f' F) {g : GtPtF D F} {g' : GtPtF D' F}
    {g'' : GtPtF D'' F} (H : IsPullGtF f p F g g') (H' : IsPullGtF f' q F g' g'') :
    IsPullGtF (f'.comp f) r F g g'' := by sorry
