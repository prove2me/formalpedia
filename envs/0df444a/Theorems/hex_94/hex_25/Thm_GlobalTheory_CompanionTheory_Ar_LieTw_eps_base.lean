-- Prove2me | Theorems.hex_94.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieTw_eps_base
-- name    : GlobalTheory.CompanionTheory.Ar.LieTw.eps_base
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:47:38.776471+00:00
-- url     : https://prove2.me/theorems/9425abe6-2e30-5d11-a988-ed222a81744e
-- title:
--   Lie Tw: eps base
-- statement:
--   The Lie Tw construction uses the eps base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean#L236-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/TwistedHodgeCptCompare.lean#L236-L239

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

theorem GlobalTheory.CompanionTheory.Ar.LieTw.eps_base {R : Type} [CommRing R] {T B : Scheme.{0}} (p : Sp (DualNumber R) ⟶ T) (h : T ⟶ B) (y : Sp R ⟶ B)
    (hp : p ≫ h = spMap (algebraMap R (DualNumber R)) ≫ y) (c : R) :
    spMap (epsMul c) ≫ p ≫ h = p ≫ h := by sorry
