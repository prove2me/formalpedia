-- Prove2me | Theorems.hex_8f.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_exists_chi
-- name    : GlobalTheory.CompanionTheory.Ar.HTTie.exists_chi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:17:45.235256+00:00
-- url     : https://prove2.me/theorems/8ff7dcc5-b316-5028-8bc6-ecabedb58b4b
-- title:
--   HTTie: exists chi
-- statement:
--   The HTTie construction uses the exists chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NatCastSmulMemHtLat.lean#L154-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/NatCastSmulMemHtLat.lean#L154-L184

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
  {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ' : QFGroup R T}
  {x : Spec (CommRingCat.of R) ⟶ X} {N : ℕ} {i : Γ'.G.left ⟶ G.left} (k : FractionRing R →+* Ω)
variable {L : LB G.left} {e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ}

theorem GlobalTheory.CompanionTheory.Ar.HTTie.exists_chi [IsCommMonObj G] [IsIntegrallyClosed R] (hw : GenWeil G L ξ N e) (hN : N ≠ 0)
    (h : Γ'.IsTorsionAlong G x N i)
    (hk : Spec.map (CommRingCat.ofHom (k.comp (algebraMap R (FractionRing R)))) ≫ x = ξ)
    (hfrac : ∀ a : Ω, ∃ b c : R, k (algebraMap R _ c) ≠ 0 ∧ a * k (algebraMap R _ c) = k (algebraMap R _ b))
    {y : Over.mk ξ ⟶ G} (hy : y ^ N = 1) :
    ∃ χ : T →* Rˣ, ∀ t (g : Over.mk ξ ⟶ G), g.left = ptG k i t → (e y g : Ω) = k (algebraMap R _ (χ t : R)) := by sorry
