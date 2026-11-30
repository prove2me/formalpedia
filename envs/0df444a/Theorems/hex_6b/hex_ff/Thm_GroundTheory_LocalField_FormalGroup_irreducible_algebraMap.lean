-- Prove2me | Theorems.hex_6b.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_irreducible_algebraMap
-- name    : GroundTheory.LocalField.FormalGroup.irreducible_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:34:43.13447+00:00
-- url     : https://prove2.me/theorems/6bffd19e-ffd1-4a93-815c-1b6a91d683cb
-- title:
--   Formal Group: irreducible algebra Map
-- statement:
--   The Formal Group construction uses the irreducible algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L62-L65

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

theorem GroundTheory.LocalField.FormalGroup.irreducible_algebraMap (hunr : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B)
    {π : A} (hπ : Irreducible π) : Irreducible (algebraMap A B π) := by sorry
