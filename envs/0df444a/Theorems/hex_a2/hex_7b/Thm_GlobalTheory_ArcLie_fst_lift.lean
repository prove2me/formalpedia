-- Prove2me | Theorems.hex_a2.hex_7b.Thm_GlobalTheory_ArcLie_fst_lift
-- name    : GlobalTheory.ArcLie.fst_lift
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:17:18.491059+00:00
-- url     : https://prove2.me/theorems/a27bed80-4b3f-4d4d-b2e5-5a29d30322ea
-- title:
--   Arc Lie: fst lift
-- statement:
--   The Arc Lie construction uses the fst lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L259-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L259-L269

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.HolHom GlobalTheory.TanMod
variable {X X' : Scheme.{0}} {G : Over X} {G' : Over X'} {f : X' ⟶ X} {φ : G'.left ⟶ G.left}
variable [GrpObj G] [GrpObj G'] (h : IsGrpPullback G' G f φ)
variable {S : Type} [CommRing S] {x' : Sp S ⟶ X'} {x : Sp S ⟶ X} (hx : x' ≫ f = x)
include h hx

theorem GlobalTheory.ArcLie.fst_lift (v : Sp (DualNumber S) ⟶ G'.left) (hv : v ≫ G'.hom = spMap (algebraMap S (DualNumber S)) ≫ x')
    (h1 : spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ v ≫ φ = (1 : Over.mk x ⟶ G).left) :
    spMap (TrivSqZeroExt.fstHom S S S).toRingHom ≫ v = (1 : Over.mk x' ⟶ G').left := by sorry
