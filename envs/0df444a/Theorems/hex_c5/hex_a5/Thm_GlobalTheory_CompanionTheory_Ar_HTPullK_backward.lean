-- Prove2me | Theorems.hex_c5.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_HTPullK_backward
-- name    : GlobalTheory.CompanionTheory.Ar.HTPullK.backward
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:08:45.192636+00:00
-- url     : https://prove2.me/theorems/c5a584ca-a416-5cef-9eb0-655149a0865a
-- title:
--   HTPull K: backward
-- statement:
--   The HTPull K construction uses the backward property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/HeightPullbackDominatingMap.lean#L216-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/HeightPullbackDominatingMap.lean#L216-L265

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
import Definitions.hex_e2.hex_f3.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HtExists
import Definitions.hex_c5.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateFunctionalUniqueStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_7a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueEquivStatement
import Definitions.hex_65.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_QuasiFiniteGroupFiniteStatement
import Definitions.hex_30.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongOrderDividesStatement
import Definitions.hex_3b.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongBaseChangeStatement
import Definitions.hex_02.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongGroupPullbackStatement
import Definitions.hex_b2.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionAlongUniqueUpToIsoStatement
import Definitions.hex_c3.hex_5b.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_HeightPullbackDominatingMap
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTPullK
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] [Algebra R R']
  {X X' : Scheme.{0}} {x : Sp R ⟶ X} {x' : Sp R' ⟶ X'} {f : X' ⟶ X}
  {G : Over X} {G' : Over X'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G'] {φ : G'.left ⟶ G.left}
  {Ω Ω' : Type} [Field Ω] [Field Ω'] {k : R →+* Ω} {k' : R' →+* Ω'} {i : Ω →+* Ω'}
  {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'} {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
  {M : LieModel G ξ V} {M' : LieModel G' ξ' V'} {j : V →+ V'}

theorem GlobalTheory.CompanionTheory.Ar.HTPullK.backward [IsIntegrallyClosed R] [IsNoetherianRing R] (hs : Function.Injective (algebraMap R R'))
    (hx : x' ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R R')) ≫ x)
    (hφ : IsGrpPullback G' G f φ) (hsm : Smooth G.hom)
    (hk : ∀ r, k' (algebraMap R R' r) = i (k r)) (hξ : ξ = Spec.map (CommRingCat.ofHom k) ≫ x)
    (hξ' : ξ' = Spec.map (CommRingCat.ofHom k') ≫ x')
    (hj : ∀ e, (M'.pt (j e)).left ≫ φ = Spec.map (CommRingCat.ofHom (dualMap i)) ≫ (M.pt e).left)
    {N : ℕ} (hN : 0 < N) (hN0 : (N : R') ≠ 0) {z : R} (hz : IsPrimitiveRoot z N)
    (h0 : M.IsHTFormOver N x k 0)
    (jd : Module.Dual Ω V →+ Module.Dual Ω' V') (hjd : ∀ w e, jd w (j e) = i (w e))
    {w' : Module.Dual Ω' V'} (H : M'.IsHTFormOver N x' k' w') :
    ∃ w, M.IsHTFormOver N x k w ∧ ∃ u' : Module.Dual Ω' V', w' = jd w + N • u' ∧
      ∀ (e : V') (v : epsAt x' ⟶ G'), IsTanAt G' x' v →
        (M'.pt e).left = Spec.map (CommRingCat.ofHom (dualMap k')) ≫ v.left → u' e ∈ k'.range := by sorry
