-- Prove2me | Theorems.hex_67.hex_62.Thm_GlobalTheory_FibreFrame_fib_snd
-- name    : GlobalTheory.FibreFrame.fib_snd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:42:43.576934+00:00
-- url     : https://prove2.me/theorems/67620779-9dcd-40a7-8358-4a4dd1b6b852
-- title:
--   Fibre Frame: fib snd
-- statement:
--   The Fibre Frame construction uses the fib snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionsExtendGermRingsAndSpanFibres.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ThetaSectionsExtendGermRingsAndSpanFibres.lean#L26-L28

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_42.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumLocallyUniformlyOnTerm
import Definitions.hex_b3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsBasisFSum
import Definitions.hex_53.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffMemSubfield
import Definitions.hex_54.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RepTransport
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_61.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaSectionsExtendGermRingsAndSpanFibres
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.FibreFrame
variable {K R : Type} [CommRing K] [CommRing R] {X Z S : Scheme.{0}} {L : LB Z} {m : ℕ}

theorem GlobalTheory.FibreFrame.fib_snd {G : Over S} {y : Sp R ⟶ S} (x : Over.mk y ⟶ G) :
    fib x ≫ pullback.snd _ _ = spMap (RingHom.id R) := by sorry
