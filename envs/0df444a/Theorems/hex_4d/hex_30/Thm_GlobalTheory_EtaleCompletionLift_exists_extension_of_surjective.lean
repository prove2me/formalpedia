-- Prove2me | Theorems.hex_4d.hex_30.Thm_GlobalTheory_EtaleCompletionLift_exists_extension_of_surjective
-- name    : GlobalTheory.EtaleCompletionLift.exists_extension_of_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:50.043909+00:00
-- url     : https://prove2.me/theorems/4d302a30-d6f7-50f3-ae60-c5f9450ec718
-- title:
--   Etale Completion Lift: exists extension of surjective
-- statement:
--   The Etale Completion Lift construction uses the exists extension of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L154-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L154-L196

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

theorem GlobalTheory.EtaleCompletionLift.exists_extension_of_surjective {O S : Type} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] {φ : O →+* S} (het : IsEtaleCompletion φ)
    (hun : ((residue S).comp φ).FormallyUnramified) {E C : Type} [CommRing E] [CommRing C] (m : Ideal E)
    [IsAdicComplete m E] (ψ : O →+* E) (h1 : (maximalIdeal O).map ψ ≤ m) (v : E →+* C) (hs : Function.Surjective v)
    (hv : RingHom.ker v = m) (u : S →+* C) (hc : u.comp φ = v.comp ψ) :
    ∃ b : S →+* E, b.comp φ = ψ ∧ v.comp b = u := by sorry
