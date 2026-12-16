-- Prove2me | Theorems.hex_49.hex_8f.Thm_GlobalTheory_Mum_Recog_weilQkIs_unique
-- name    : GlobalTheory.Mum.Recog.weilQkIs_unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:17:56.67402+00:00
-- url     : https://prove2.me/theorems/498f8d43-8d89-56e7-8efb-a9f96a842fb1
-- title:
--   Recog: weil Qk Is unique
-- statement:
--   The Recog construction uses the weil Qk Is unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilIsIffPull.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilIsIffPull.lean#L206-L209

import Mathlib
import Definitions.hex_28.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodLabRankOne
import Definitions.hex_93.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabelsInducedAllEmbeddingsOfGalois
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_67.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationValuesIsoFieldPullback
import Definitions.hex_25.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisationGeneratingSectionPullbackLocalBase
import Definitions.hex_b5.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecondIffFirstAndRest
import Definitions.hex_64.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueLineGen
import Definitions.hex_af.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocallyOfFiniteTypeKer
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsIffOfIsGrpPullbackComm
import Definitions.hex_9f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilIsIffPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Recog
open GlobalTheory.LabTrans GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.Ex
variable {R W : Type} [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] {φ : R →+* W}
  {A : PolAV (Sp (FractionRing R))} {A' : PolAV (Sp (FractionRing W))} {a : A'.A.left ⟶ A.A.left}
  {F F' : Type} [Field F] [Field F'] [Algebra (FractionRing R) F] [Algebra (FractionRing R) F']
  [Algebra (FractionRing W) F']
variable {R W : Type} [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] {φ : R →+* W} {I : Ideal R} {D : DegData R I}
  {D' : DegPre W} (hD : IsPullDeg φ D.toPre D') {F F' : Type} [Field F] [Field F'] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R) F'] [Algebra (FractionRing W) F'] (c : Compat φ F') (em : F →ₐ[FractionRing R] F')
  (hB' : D'.TauBimult) {A : PolAV (Sp (FractionRing R))} {A' : PolAV (Sp (FractionRing W))} {a : A'.A.left ⟶ A.A.left}

theorem GlobalTheory.Mum.Recog.weilQkIs_unique {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F]
    [Algebra (FractionRing R) F] {k : ℕ} (hB : D.TauBimult) (hk : 1 ≤ k) {p q : QkPt D F k} {z z' : F}
    (h : WeilQkIs D F k p q z) (h' : WeilQkIs D F k p q z') : z = z' := by sorry
