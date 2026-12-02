-- Prove2me | Theorems.hex_68.hex_35.Thm_LeCun1988_first_condition_iff
-- name    : LeCun1988.first_condition_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:00:33.47517+00:00
-- url     : https://prove2.me/theorems/6835afa2-eab9-53bc-af5a-e197ad20080e
-- title:
--   First condition is the forward pass
-- statement:
--   All derivatives $\partial L/\partial B(k+1)$, $k<N$, vanish if and only if $X(j)$ equals the forward pass from $X(0)$ for every $j\le N$.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf Section 2.2.1

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem first_condition_iff {E Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    {F : ℕ → E → Θ → E} {N : ℕ} {X : ℕ → E} {W : ℕ → Θ} :
    (∀ k < N, ContinuousLinearMap.apply ℝ ℝ (X (k + 1) - F k (X k) (W k)) = 0) ↔
      ∀ j ≤ N, X j = forward F (X 0) W j := by sorry
end LeCun1988
