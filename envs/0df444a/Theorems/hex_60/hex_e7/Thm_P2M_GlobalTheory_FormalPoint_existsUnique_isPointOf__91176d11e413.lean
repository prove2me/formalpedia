-- Prove2me | Theorems.hex_60.hex_e7.Thm_P2M_GlobalTheory_FormalPoint_existsUnique_isPointOf__91176d11e413
-- name    : P2M_GlobalTheory_FormalPoint_existsUnique_isPointOf__91176d11e413
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:13:25.034018+00:00
-- url     : https://prove2.me/theorems/60e755fa-fa81-574a-986f-ae8bb0b215b3
-- title:
--   P2 M Global Theory Formal Point exists Unique is Point Of  91176d11e413: P2 M Global Theory Formal Point exists Unique is Point Of  91176d11e413
-- statement:
--   The P2 M Global Theory Formal Point exists Unique is Point Of  91176d11e413 construction uses the P2 M Global Theory Formal Point exists Unique is Point Of  91176d11e413 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean#L507-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsUniqueIsPointOfDualNumber.lean#L507-L510

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] (I : Ideal R) {S : Type} [CommRing S] (φ : R →+* S)
variable {φ} {G : Over (Spec (CommRingCat.of R))}
variable {I} [IsDomain R] {D : DegData R I} {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
variable [IsLocalRing S]

theorem P2M_GlobalTheory_FormalPoint_existsUnique_isPointOf__91176d11e413 [IsAdicComplete (I.map φ) S] {s : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)}
    (hs : s = spMap φ) (g : GtPt D.toPre (Over.mk s)) : ∃! x : Over.mk s ⟶ G, IsPointOf U g x := by sorry

alias «GlobalTheory».«FormalPoint».«existsUnique_isPointOf'» := P2M_GlobalTheory_FormalPoint_existsUnique_isPointOf__91176d11e413
