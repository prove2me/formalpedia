-- Prove2me | Theorems.hex_bf.hex_a3.Thm_GlobalTheory_ThBe0_isFrob_of_rootOfUnity
-- name    : GlobalTheory.ThBe0.isFrob_of_rootOfUnity
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:40:34.060687+00:00
-- url     : https://prove2.me/theorems/bfa30dac-5420-5df4-8f01-cdfdb9c4bb13
-- title:
--   Th Be0: is Frob of root Of Unity
-- statement:
--   The Th Be0 construction uses the is Frob of root Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCoeEqOfPowEqOne.lean#L37-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsCoeEqOfPowEqOne.lean#L37-L93

import Mathlib
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgEquivRootOfUnityEqPow
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_0a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCoeEqOfPowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThBe0
open Formalism.MainNotions.GL3Theta IsLocalRing Polynomial

theorem GlobalTheory.ThBe0.isFrob_of_rootOfUnity {l : ℕ} [Fact l.Prime] (σ : ℂ_[l] →+* ℂ_[l]) (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (hζ : ∀ (ζ : ℂ_[l]) (n : ℕ), 0 < n → Nat.Coprime n l → ζ ^ n = 1 → σ ζ = ζ ^ l) : IsFrob σ := by sorry
