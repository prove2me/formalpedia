-- Prove2me | Theorems.hex_c9.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_LocFn_Transfer_eps_left_iff
-- name    : GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.eps_left_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:47:54.154053+00:00
-- url     : https://prove2.me/theorems/c92e830e-90b2-4296-a512-21e87c1fd87c
-- title:
--   Transfer: eps left iff
-- statement:
--   The Transfer construction uses the eps left iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StableEigenTangentsPullback.lean#L120-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/StableEigenTangentsPullback.lean#L120-L132

import Mathlib
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_ProjectiveLattices_VAtVNeBot
import Definitions.hex_e6.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_RulInst
import Definitions.hex_e3.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEig
import Definitions.hex_b9.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StableEigenTangentsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.LocFn
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocFn GlobalTheory.CompanionTheory.Ar.LocFn.Transfer
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S}
  {φ : G'.left ⟶ G.left} {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.LocFn.Transfer.eps_left_iff (h : IsGrpPullback G' G f φ) (y : Sp R ⟶ S') (c : R) (u v : epsAt y ⟶ G') :
    (tanMap h y u).left = spMap (epsMul c) ≫ (tanMap h y v).left ↔ u.left = spMap (epsMul c) ≫ v.left := by sorry
