-- Prove2me | Theorems.hex_7a.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_ringModel_left
-- name    : GlobalTheory.CompanionTheory.Ar.LieTw.ringModel_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:54:01.935445+00:00
-- url     : https://prove2.me/theorems/7aed4f07-7809-59e3-bf57-97e16fcc3d23
-- title:
--   Lie Tw: ring Model left
-- statement:
--   The Lie Tw construction uses the ring Model left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean#L212-L218

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_0a.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMap
import Definitions.hex_72.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeCptCompare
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieTw
variable {S : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R'] {G : Over S} [GrpObj G]
variable (ψ : R' ≃+* R) (x' : Sp R' ⟶ S)

theorem GlobalTheory.CompanionTheory.Ar.LieTw.ringModel_left {L : Type} [AddCommGroup L] [Module R L] [Module R' L]
    (hL : ∀ (a : R') (e : L), a • e = ψ a • e) (M : LieModel G (spMap ψ.toRingHom ≫ x') L) (e : L) :
    spMap (dualMap ψ.toRingHom) ≫ ((ringModel ψ x' hL M).pt e).left = (M.pt e).left := by sorry
