-- Prove2me | Theorems.hex_a2.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_HTPull_isHT_move
-- name    : GlobalTheory.CompanionTheory.Ar.HTPull.isHT_move
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:13.278858+00:00
-- url     : https://prove2.me/theorems/a275e744-820b-5d61-8a87-72e7bc734507
-- title:
--   HTPull: is HT move
-- statement:
--   The HTPull construction uses the is HT move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OmegaLatticeDominantCompat.lean#L70-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/OmegaLatticeDominantCompat.lean#L70-L85

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_a9.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateLatticeLeOmegaStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_9e.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsBaseChangeGroupStatement
import Definitions.hex_96.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalBaseChangeStatement
import Definitions.hex_63.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsHodgeTateFunctionalStatement
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_30.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongOrderDividesStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_02.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullbackStatement
import Definitions.hex_b2.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIsoStatement
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompat
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTPull

theorem GlobalTheory.CompanionTheory.Ar.HTPull.isHT_move {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] (Γ : BT.QFGroup R T)
    {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [GrpObj G'] {f : S' ⟶ S} {φ : G'.left ⟶ G.left}
    (hφ : IsPullback φ G'.hom G.hom f) {x' : Sp R ⟶ S'} {y : Sp R ⟶ S} {i₁ : Γ.G.left ⟶ G.left}
    {i' : Γ.G.left ⟶ G'.left} (hi' : i' ≫ φ = i₁) (hover : i' ≫ G'.hom = Γ.G.hom ≫ x') {L : Type} [AddCommGroup L]
    [Module R L] {Ma : LieModel G y L} {Mb : LieModel G' x' L} (h : ∀ e, (Mb.pt e).left ≫ φ = (Ma.pt e).left)
    {N : ℕ} {χ : T →* Rˣ} {w : Module.Dual R L} (H : Γ.IsHT i₁ Ma N χ w) : Γ.IsHT i' Mb N χ w := by sorry
