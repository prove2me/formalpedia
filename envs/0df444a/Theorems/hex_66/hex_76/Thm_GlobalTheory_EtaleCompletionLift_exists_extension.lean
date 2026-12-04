-- Prove2me | Theorems.hex_66.hex_76.Thm_GlobalTheory_EtaleCompletionLift_exists_extension
-- name    : GlobalTheory.EtaleCompletionLift.exists_extension
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:20:53.46029+00:00
-- url     : https://prove2.me/theorems/6676a987-abab-5b1e-8db4-6bc0a46f52b3
-- title:
--   Etale Completion Lift: exists extension
-- statement:
--   The Etale Completion Lift construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L198-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsExtensionEtaleCompletionToCompleteLocal.lean#L198-L209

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

theorem GlobalTheory.EtaleCompletionLift.exists_extension : ∀ (O R' E Ω : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [CommRing R']
    [IsLocalRing R'] [IsNoetherianRing R'] [CommRing E] [IsLocalRing E] [Field Ω] (φ' : O →+* R') (ψ : O →+* E)
    (u' : R' →+* Ω) (v : E →+* Ω), IsEtaleCompletion φ' → ((residue R').comp φ').FormallyUnramified →
    IsAdicComplete (maximalIdeal E) E → IsLocalHom ψ → RingHom.ker u' = maximalIdeal R' →
    RingHom.ker v = maximalIdeal E → v.comp ψ = u'.comp φ' → (∀ r : R', u' r ∈ v.range) →
    ∃ b : R' →+* E, b.comp φ' = ψ ∧ v.comp b = u' := by sorry
