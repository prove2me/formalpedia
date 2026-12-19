-- Prove2me | Theorems.hex_65.hex_6e.Thm_DeliberationMatching_corollary_4_4
-- name    : DeliberationMatching.corollary_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:40.67686+00:00
-- url     : https://prove2.me/theorems/656e209a-c8dc-5f12-99e3-0d6f448f3fbe
-- title:
--   Corollary 4.4 — every randomized rule using preferences and deliberations has distortion at least 1.5
-- statement:
--   For every finite candidate set with at least two candidates there is a finite electorate such that for every randomized rule whose input is the ranking profile and the outcome table of every pair of voters, some consistent instance and candidate $B$ have $SC(B)>0$ and expected social cost $\sum_c p(c)\,SC(c)\ge\tfrac32\,SC(B)$, where $p$ is the rule's lottery.
--
--   Differences from the source:
--   - generalization: even with m = 2 candidates → every finite candidate set with at least 2 candidates; reason: the case of exactly two candidates is an instance of the Lean statement
--   - reading: a rule that uses individual preferences and the outcomes of pairwise deliberations → a function of the ranking profile and the outcome of every pair of voters on every pair of candidates; reason: footnote 6: the richest input, so the bound holds 'regardless of the protocol used for constructing deliberating pairs'
--   - reading: distortion of a randomized rule (not defined in the paper) → expected social cost over the rule's lottery against SC(B); reason: the standard notion ([5, 14]) and the one the proof uses ('randomize equally between A and B')
--   - encoding: a latent metric space containing voters and candidates as points → a pseudometric on V ⊕ C (distinct voters or candidates may be at distance 0); reason: the paper's instances co-locate voters and candidates; a metric space of points is exactly a pseudometric on the labels
-- source:
--   Munagala, Ye, Zhang, Deliberation via Matching, arXiv:2511.00986v2, Corollary 4.4, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_02.hex_b0.Def_DeliberationMatching_DeliberationOutcome
import Definitions.hex_34.hex_7f.Def_DeliberationMatching_SocialChoiceRules

set_option autoImplicit false

namespace DeliberationMatching

open PctDistortion

/-- **Corollary 4.4** (arXiv:2511.00986v2, p. 10): any randomized social choice rule that uses
individual preferences and the outcomes of pairwise deliberations has distortion at least `1.5`,
even with `m = 2` candidates. For every finite candidate set with at least two candidates there
is a finite electorate such that for every randomized rule `S` some consistent instance and
candidate `B` have `SC(B) > 0` and expected social cost `Σ_c S(profile, outcomes)(c) · SC(c) ≥
(3/2) · SC(B)`. -/
theorem corollary_4_4 (C : Type) [Fintype C] (hC : 2 ≤ Fintype.card C) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V),
      ∀ S : RandRule V C,
        ∃ (E : Election V C) (D : V ⊕ C → V ⊕ C → ℝ) (out : V → V → C → C → Prop),
          IsPseudometric D ∧ Consistent E D ∧ IsDeliberationOutcome D out ∧
          ∃ B : C, 0 < socialCost D B ∧ 3 / 2 * socialCost D B ≤ lotteryCost D (S E out) := by sorry

end DeliberationMatching
