-- Prove2me | Theorems.hex_be.hex_9a.Thm_BoundedRandDistortion_remark_7_8_uniform_list
-- name    : BoundedRandDistortion.remark_7_8_uniform_list
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:22.34381+00:00
-- url     : https://prove2.me/theorems/be9a537b-95ab-5e6b-86d4-de0dc5a13f59
-- title:
--   Remark 7.8 — the rule is uniform selection from a constant-size list
-- statement:
--   There are a constant $N$, a constant $c<3$ and a rule mapping every election ($n,m\ge1$) to a list of between $1$ and $N$ candidates (repetitions allowed) such that selecting uniformly at random from the list has metric distortion at most $c$.
--
--   Differences from the source:
--   - reading: the combined rule of Theorem 7.6 (with rational μ and small-support components) is equivalent to uniform selection from a constant-size list → there exist N, c < 3 and a list-valued rule with list lengths in [1, N] whose uniform lottery has distortion at most c; reason: the remark's content is that a rule with distortion below 3 can be realised as uniform selection from a list of constant size; rational probabilities are implied by the list form
--   - encoding: arbitrary finite elections → finite nonempty types V, C in the universe Type; reason: as in Corollary 7.7
-- source:
--   arXiv:2602.08871v2, Remark 7.8, p. 37 (PDF 39)

import Definitions.hex_7b.hex_4c.Def_BoundedRandDistortion_RandomizedRule

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Remark 7.8 (PDF p. 39). There are a constant `N`, a constant `c < 3` and a rule that maps
every election (`n, m ≥ 1`) to a list of between `1` and `N` candidates (repetitions allowed)
such that selecting uniformly at random from the list has metric distortion at most `c`. -/
theorem remark_7_8_uniform_list :
    ∃ N : ℕ, ∃ c : ℝ, c < 3 ∧
      ∃ g : ∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C],
          Election V C → List C,
        (∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C] (E : Election V C),
          1 ≤ (g V C E).length ∧ (g V C E).length ≤ N) ∧
        RuleDistortionAtMost (fun V C _ _ _ _ E => listLottery (g V C E)) c := by sorry

end BoundedRandDistortion
