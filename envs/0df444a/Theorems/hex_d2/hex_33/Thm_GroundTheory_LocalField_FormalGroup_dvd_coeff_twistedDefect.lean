-- Prove2me | Theorems.hex_d2.hex_33.Thm_GroundTheory_LocalField_FormalGroup_dvd_coeff_twistedDefect
-- name    : GroundTheory.LocalField.FormalGroup.dvd_coeff_twistedDefect
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:48:26.863782+00:00
-- url     : https://prove2.me/theorems/d2331b57-3f8a-4142-a5ba-d3dcf0f8a76b
-- title:
--   Formal Group: dvd coeff twisted Defect
-- statement:
--   The Formal Group construction uses the dvd coeff twisted Defect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L172-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L172-L229

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  (σ : B →ₐ[A] B)
variable (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hunr hσ

theorem GroundTheory.LocalField.FormalGroup.dvd_coeff_twistedDefect {π : A} (hπB : Irreducible (algebraMap A B π)) {u : A}
    {f g : PowerSeries A} (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries (u * π) g)
    {ι : Type*} [Finite ι] (φ : MvPowerSeries ι B) (e : ι →₀ ℕ) :
    algebraMap A B π ∣ coeff e (twistedDefect (σ : B →+* B) (PowerSeries.map (algebraMap A B) g)
      (PowerSeries.map (algebraMap A B) f) φ) := by sorry
