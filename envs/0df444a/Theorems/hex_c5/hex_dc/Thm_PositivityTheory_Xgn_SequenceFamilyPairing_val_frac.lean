-- Prove2me | Theorems.hex_c5.hex_dc.Thm_PositivityTheory_Xgn_SequenceFamilyPairing_val_frac
-- name    : PositivityTheory.Xgn.SequenceFamilyPairing.val_frac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:21:35.785162+00:00
-- url     : https://prove2.me/theorems/c5dcbcaa-ab77-5017-872c-2afa4df60e72
-- title:
--   Sequence Family Pairing: val frac
-- statement:
--   The Sequence Family Pairing construction uses the val frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceFamilyPairing.lean#L53-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/SequenceFamilyPairing.lean#L53-L100

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_cc.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_OmegaLatticeDominantCompat
import Definitions.hex_91.hex_80.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsFunctionAtPoint
import Definitions.hex_1e.hex_a7.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SequenceFamilyPairing
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SequenceFamilyPairing

theorem PositivityTheory.Xgn.SequenceFamilyPairing.val_frac {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] (hsm : Smooth G.hom)
    {Ω R : Type} [Field Ω] [CommRing R] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (φ : R →+* Ω) (hφ : Function.Injective φ) (x : Spec (CommRingCat.of R) ⟶ X) (hx : spMap φ ≫ x = ξ)
    (z : Spec (CommRingCat.of R)) (hz : genPt ξ ⤳ x z)
    {L Li : Type} [AddCommGroup L] [Module R L] [AddCommGroup Li] [Module Ω Li]
    (M₀ : LieModel G x L) (M : LieModel G ξ Li) (j₀ : L → Li)
    (hj₀ : ∀ v, (M.pt (j₀ v)).left = Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ (M₀.pt v).left)
    (u₀ : Module.Dual R L) (u : Module.Dual Ω Li) (hu : ∀ v, u (j₀ v) = φ (u₀ v))
    (e : Li) (he : e ∈ M.lat ⟨x z, hz⟩) : ∃ r s : R, s ∉ z.asIdeal ∧ φ s * u e = φ r := by sorry
