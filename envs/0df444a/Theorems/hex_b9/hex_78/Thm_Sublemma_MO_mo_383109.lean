-- Prove2me | Theorems.hex_b9.hex_78.Thm_Sublemma_MO_mo_383109
-- name    : Sublemma.MO.mo_383109
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:53:51.191602+00:00
-- url     : https://prove2.me/theorems/b9783a70-dd67-508b-aa84-5d7508086c9a
-- title:
--   Using an unregularized minimizer to constrain a regularized search
-- statement:
--   # Using an unregularized minimizer to constrain a regularized search
--
--   Source: https://mathoverflow.net/questions/383109
--   Credit: @marcusbuffett
--
--   The goal is to minimize f(x) + ‖x‖₂² on the unit cube using a known
--   minimum-norm minimizer p of f. The first clause justifies restricting the
--   search to the closed ball of radius ‖p‖₂: every feasible x outside it
--   has strictly larger regularized objective than p. The ball restriction was
--   suggested in the discussion by fedja (https://mathoverflow.net/posts/comments/974475).
--
--   The two examples have coefficients −1, are multiaffine and nonconvex, and
--   have the same unique minimizer (1,1) and minimum value −2 for f. Their
--   regularized minimizers are (2/3,1/3) and (1/3,2/3), respectively. The shared
--   unregularized optimizer therefore provides the search bound while leaving
--   the regularized minimizer dependent on the rest of f.
-- source:
--   https://mathoverflow.net/questions/383109

import Mathlib
import Definitions.hex_1a.hex_f1.Def_Sublemma_Rem_mo_383109

set_option autoImplicit false

open Problem
open scoped BigOperators

namespace Sublemma.MO
theorem mo_383109 : (∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (p x : Fin n → ℝ),
    minimizes f p → x ∈ cube n → penalty p < penalty x →
    regularized f p < regularized f x) ∧
  (∀ i : Fin 2, ¬ ConvexOn ℝ (cube 2) (exampleCost i) ∧
    (∀ x, minimizes (exampleCost i) x ↔ x = 1) ∧
    (∀ x, minimizes (regularized (exampleCost i)) x ↔ x = exampleOptimum i)) := by sorry
end Sublemma.MO
