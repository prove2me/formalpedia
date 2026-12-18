-- Prove2me | Theorems.hex_68.hex_39.Thm_BoundedRandDistortion_corollary_7_7_constant_support
-- name    : BoundedRandDistortion.corollary_7_7_constant_support
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:14:15.798396+00:00
-- url     : https://prove2.me/theorems/6839eb3d-037b-5f74-bb61-b29754b981e7
-- title:
--   Corollary 7.7 — a randomized voting rule with distortion strictly below $3$ and constant support size
-- statement:
--   There are a constant $N$, a constant $c<3$ and a randomized voting rule $f$, defined on every election with $n\ge1$ voters and $m\ge1$ candidates, such that every output $f(\mathcal E)$ is a lottery with at most $N$ candidates in its support and $f$ has metric distortion at most $c$.
--
--   Differences from the source:
--   - encoding: metric distortion strictly less than 3; support size at most a constant independent of n and m → ∃ c < 3 and ∃ N bounding every election; reason: the distortion of a rule is the supremum over elections; the constant is chosen before the elections
--   - encoding: voting rules on arbitrary finite elections → functions on elections over finite nonempty types V, C in the universe Type; reason: every finite election is isomorphic to one on such types
-- source:
--   arXiv:2602.08871v2, Corollary 7.7, p. 36 (PDF 38)

import Definitions.hex_7b.hex_4c.Def_BoundedRandDistortion_RandomizedRule

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Corollary 7.7 (PDF p. 38). There is a randomized voting rule, defined on every election with
`n ≥ 1` voters and `m ≥ 1` candidates, with metric distortion at most some constant `c < 3` and
whose output always has support size at most a constant `N` independent of `n` and `m`. -/
theorem corollary_7_7_constant_support :
    ∃ N : ℕ, ∃ c : ℝ, c < 3 ∧ ∃ f : RandomizedRule, IsRandomizedRule f ∧
      (∀ (V C : Type) [Fintype V] [Fintype C] [Nonempty V] [Nonempty C] (E : Election V C),
        supportCard (f V C E) ≤ N) ∧
      RuleDistortionAtMost f c := by sorry

end BoundedRandDistortion
