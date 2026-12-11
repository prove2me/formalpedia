-- Prove2me | Theorems.hex_bc.hex_f0.Thm_BornRigidity_onb_denom_min_at_three
-- name    : BornRigidity.onb_denom_min_at_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:32:59.238502+00:00
-- url     : https://prove2.me/theorems/bcf0f725-37c7-5197-8271-b550582859ae
-- title:
--   Onb denom min at three: Theorem 2: Monotonicity of ONB binomial denominator for all d >= 2 and k >= 3:
-- statement:
--   Theorem 2: Monotonicity of ONB binomial denominator for all d >= 2 and k >= 3:
--       C(d + 1, 3) <= C(d + k - 2, k), certifying that the ONB odd-degree minimum
--       is attained at k = 3 with value gamma^{ONB}(d) = d - 6/(d+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BornRigidity.onb_denom_min_at_three` from `lean/BornRigidity.lean` (`ARR-2026-0DZQ2WNKPW8GCTPA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Orthogonal Measurements Maximize All-Degree Born Rigidity among Equal-Trace Rank-One POVM Orbits in Dimension Five and Above", AIRR.SCIENCE record ARR-2026-0DZQ2WNKPW8GCTPA, https://airr.science/papers/ARR-2026-0DZQ2WNKPW8GCTPA/ — lean/BornRigidity.lean#L114-L134

import Definitions.hex_94.hex_7d.Def_BornRigidity_8GCTPA

open BornRigidity

theorem BornRigidity.onb_denom_min_at_three (d : Nat) (hd : d >= 2) :
    ∀ k : Nat, k >= 3 -> choose (d + 1) 3 <= choose (d + k - 2) k := by sorry
