-- Prove2me | Theorems.hex_a0.hex_ad.Thm_GlobalTheory_exists_basicOpen_isUnit_of_notMem_map
-- name    : GlobalTheory.exists_basicOpen_isUnit_of_notMem_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:21.936875+00:00
-- url     : https://prove2.me/theorems/a0ad4656-08a0-432c-b53b-dbf4bc2ff42a
-- title:
--   Global Theory: exists basic Open is Unit of not Mem map
-- statement:
--   The Global Theory construction uses the exists basic Open is Unit of not Mem map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenIsUnitOfNotMemMap.lean#L7-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasicOpenIsUnitOfNotMemMap.lean#L7-L55

import Mathlib
import Definitions.hex_cc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenIsUnitOfNotMemMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalization

theorem GlobalTheory.exists_basicOpen_isUnit_of_notMem_map :
    ∀ (S : Type) [CommRing S] (f₀ : S) (q : Ideal S), q.IsPrime → f₀ ∉ q →
      ∀ (J : Type) [Finite J] (m : J → Localization.Away f₀),
        (∀ i, m i ∉ Ideal.map (algebraMap S (Localization.Away f₀)) q) →
        ∃ f : S, f ∉ q ∧ ∃ φ : Localization.Away f₀ →ₐ[S] Localization.Away f,
          ∀ i, IsUnit (φ (m i)) := by sorry
