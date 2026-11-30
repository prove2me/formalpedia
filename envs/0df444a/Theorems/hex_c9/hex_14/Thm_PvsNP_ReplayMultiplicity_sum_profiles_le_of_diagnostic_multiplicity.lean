-- Prove2me | Theorems.hex_c9.hex_14.Thm_PvsNP_ReplayMultiplicity_sum_profiles_le_of_diagnostic_multiplicity
-- name    : PvsNP.ReplayMultiplicity.sum_profiles_le_of_diagnostic_multiplicity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T18:26:45.046837+00:00
-- url     : https://prove2.me/theorems/c914cc0b-c518-4da9-a4f5-1f856bbd2a82
-- title:
--   Diagnostic ambiguity bounds total replay multiplicity
-- statement:
--   Each anchor has a finite collection of replay profiles. For that anchor, its profiles emit distinct accepted words and preserve the anchor signature. If an accepted word has at most a fixed number of matching anchors, then the total number of anchor-profile pairs is at most that number times the number of accepted words.
-- source:
--   Replay counting without requiring an injective diagnostic prefix.

import Mathlib

theorem PvsNP.ReplayMultiplicity.sum_profiles_le_of_diagnostic_multiplicity
    {Anchor Profile Word Signature : Type*} [DecidableEq Word] [DecidableEq Signature]
    (anchors : Finset Anchor) (profiles : Anchor → Finset Profile) (accepted : Finset Word)
    (replay : Anchor → Profile → Word) (signature : Anchor → Signature)
    (readSignature : Word → Signature) (multiplicity : ℕ)
    (valid : ∀ a ∈ anchors, ∀ p ∈ profiles a, replay a p ∈ accepted)
    (injective : ∀ a ∈ anchors, Set.InjOn (replay a) (profiles a : Set Profile))
    (preserved : ∀ a ∈ anchors, ∀ p ∈ profiles a, readSignature (replay a p) = signature a)
    (maxFiber : ∀ word ∈ accepted,
      (anchors.filter (fun a => signature a = readSignature word)).card ≤ multiplicity) :
    (∑ a ∈ anchors, (profiles a).card) ≤ multiplicity * accepted.card := by sorry
