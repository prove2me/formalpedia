-- Prove2me | Theorems.hex_69.hex_03.Thm_GlobalTheory_WeilIntegral_exists_open_generic_le
-- name    : GlobalTheory.WeilIntegral.exists_open_generic_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:51:31.613276+00:00
-- url     : https://prove2.me/theorems/69031027-583f-5f05-b128-6e69d3771474
-- title:
--   Weil Integral: exists open generic le
-- statement:
--   The Weil Integral construction uses the exists open generic le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivialisingOpenExists.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TrivialisingOpenExists.lean#L15-L47

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_60.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RigidifiedOfChart
import Definitions.hex_52.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialisingOpenExists
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HTLat
open GlobalTheory GlobalTheory.WeilIntegral

theorem GlobalTheory.WeilIntegral.exists_open_generic_le (p : ℕ) (O : Type) [CommRing O] (h : SpecialFibreNotInClosure p O)
    {X : Scheme.{0}} [IsIntegral X] (f : X ⟶ Sp O) [Smooth f] (x : X)
    (hx : (p : O) ∈ PrimeSpectrum.asIdeal (R := O) (f x)) (W : X.Opens) (hW : (W : Set X).Nonempty) :
    ∃ U : X.Opens, (∃ y : X, y ∈ U ∧ (p : O) ∈ PrimeSpectrum.asIdeal (R := O) (f y)) ∧
      ∀ y ∈ U, PrimeSpectrum.asIdeal (R := O) (f y) = ⊥ → y ∈ W := by sorry
