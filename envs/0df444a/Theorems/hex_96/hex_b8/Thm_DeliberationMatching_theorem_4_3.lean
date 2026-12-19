-- Prove2me | Theorems.hex_96.hex_b8.Thm_DeliberationMatching_theorem_4_3
-- name    : DeliberationMatching.theorem_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:03.047483+00:00
-- url     : https://prove2.me/theorems/96b8321d-2f9b-556b-b501-66ccd9d7b009
-- title:
--   Theorem 4.3 — every deterministic rule using preferences and deliberations has distortion at least 2
-- statement:
--   For every finite candidate set with at least two candidates there is a finite electorate such that every deterministic rule whose input is the ranking profile and the deliberation outcome of every pair of voters on every pair of candidates is fooled by some instance: there are a consistent pseudometric, a consistent ranking profile and outcome table, and a candidate $B$ with $SC(B)>0$ and $SC(\text{rule's choice})\ge2\,SC(B)$.
--
--   Differences from the source:
--   - generalization: even with m = 2 candidates → every finite candidate set with at least 2 candidates; reason: the case of exactly two candidates is an instance of the Lean statement
--   - reading: a rule that uses individual preferences and the outcomes of pairwise deliberations → a function of the ranking profile and the outcome of every pair of voters on every pair of candidates; reason: footnote 6: the richest input, so the bound holds 'regardless of the protocol used for constructing deliberating pairs'
--   - reading: distortion at least 2 → one electorate for all rules; for each rule a consistent instance with SC(rule's choice) ≥ 2·SC(B), SC(B) > 0; reason: the proof's two instances share the electorate and the rule's input, and attain the ratio 2
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Theorem 4.3, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_02.hex_b0.Def_DeliberationMatching_DeliberationOutcome
import Definitions.hex_34.hex_7f.Def_DeliberationMatching_SocialChoiceRules

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Theorem 4.3** (arXiv:2511.00986v2, p. 10): any deterministic social choice rule that uses
individual preferences and the outcomes of pairwise deliberations has distortion at least `2`,
even with `m = 2` candidates. For every finite candidate set with at least two candidates there
is a finite electorate such that every rule `S` — whose input is the profile of rankings and the
deliberation outcome of every pair of voters on every pair of candidates — is fooled by some
consistent instance: some candidate `B` has `SC(B) > 0` and `SC(S(profile, outcomes)) ≥ 2 · SC(B)`. -/
theorem theorem_4_3 (C : Type) [Fintype C] (hC : 2 ≤ Fintype.card C) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V),
      ∀ S : DetRule V C,
        ∃ (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (out : V → V → C → C → Prop),
          IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧
          ∃ B : C, 0 < socialCost D B ∧ 2 * socialCost D B ≤ socialCost D (S E out) := by sorry

end DeliberationMatching
