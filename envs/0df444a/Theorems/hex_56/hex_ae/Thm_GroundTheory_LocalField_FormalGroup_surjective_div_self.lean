-- Prove2me | Theorems.hex_56.hex_ae.Thm_GroundTheory_LocalField_FormalGroup_surjective_div_self
-- name    : GroundTheory.LocalField.FormalGroup.surjective_div_self
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:17:39.463656+00:00
-- url     : https://prove2.me/theorems/56ae371d-557d-5315-93b6-364bfb18b9b9
-- title:
--   Formal Group: surjective div self
-- statement:
--   The Formal Group construction uses the surjective div self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L191-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L191-L199

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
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
open IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)] [IsAdicComplete (maximalIdeal B) B]
  (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
include hunr hσ

theorem GroundTheory.LocalField.FormalGroup.surjective_div_self :
    Function.Surjective fun u : Bˣ => Units.map (σ : B →* B) u / u := by sorry
