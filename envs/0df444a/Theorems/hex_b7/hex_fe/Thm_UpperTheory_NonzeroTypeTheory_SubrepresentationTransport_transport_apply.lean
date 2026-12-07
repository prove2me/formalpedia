-- Prove2me | Theorems.hex_b7.hex_fe.Thm_UpperTheory_NonzeroTypeTheory_SubrepresentationTransport_transport_apply
-- name    : UpperTheory.NonzeroTypeTheory.SubrepresentationTransport.transport_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:36:15.093664+00:00
-- url     : https://prove2.me/theorems/b7fe2243-174b-5838-b919-0ae306a21861
-- title:
--   Subrepresentation Transport: transport apply
-- statement:
--   The Subrepresentation Transport construction uses the transport apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SubrepresentationTransport.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/SubrepresentationTransport.lean#L25-L28

import Definitions.hex_33.hex_61.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SmoothRepIrreducibleSubcontainingVector
import Definitions.hex_96.hex_45.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SubrepresentationTransport
import Theorems.hex_c2.hex_73.Thm_Formalism_HN_QuotientRealization_transport_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.NonzeroTypeTheory
open UpperTheory.NonzeroTypeTheory.SubrepresentationTransport
variable {K : Type} [Group K] {m : ℕ}

theorem UpperTheory.NonzeroTypeTheory.SubrepresentationTransport.transport_apply (V : Representation ℂ K (Fin m → ℂ)) (S : Submodule ℂ (Fin m → ℂ))
    (hS : ∀ k, ∀ s ∈ S, V k s ∈ S) {d : ℕ} (e : (Fin d → ℂ) ≃ₗ[ℂ] S) (k : K) (v : Fin d → ℂ) :
    ((e (transport V S hS e k v) : S) : Fin m → ℂ) = V k (e v) := by sorry
