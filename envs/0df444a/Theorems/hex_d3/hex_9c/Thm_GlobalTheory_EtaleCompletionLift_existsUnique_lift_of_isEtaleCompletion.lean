-- Prove2me | Theorems.hex_d3.hex_9c.Thm_GlobalTheory_EtaleCompletionLift_existsUnique_lift_of_isEtaleCompletion
-- name    : GlobalTheory.EtaleCompletionLift.existsUnique_lift_of_isEtaleCompletion
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:44.087336+00:00
-- url     : https://prove2.me/theorems/d39c3ec2-a0db-5964-888f-332d6ff31664
-- title:
--   Etale Completion Lift: exists Unique lift of is Etale Completion
-- statement:
--   The Etale Completion Lift construction uses the exists Unique lift of is Etale Completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L129-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L129-L141

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_4b.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionEtaleCompletionToCompleteLocal
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal
open GlobalTheory GlobalTheory.EtaleCompletionLift

theorem GlobalTheory.EtaleCompletionLift.existsUnique_lift_of_isEtaleCompletion {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {φ : O →+* S} (h : IsEtaleCompletion φ)
    (hun : ((residue S).comp φ).FormallyUnramified)
    (n : ℕ) {B C : Type} [CommRing B] [CommRing C] (χ : O →+* B) (hχ : ∀ x ∈ maximalIdeal O ^ (n + 1), χ x = 0)
    (w : B →+* C) (hw : Function.Surjective w) (hK : IsNilpotent (RingHom.ker w)) (g : S →+* C)
    (hg : g.comp φ = w.comp χ) :
    ∃! F : S →+* B, F.comp φ = χ ∧ w.comp F = g := by sorry
