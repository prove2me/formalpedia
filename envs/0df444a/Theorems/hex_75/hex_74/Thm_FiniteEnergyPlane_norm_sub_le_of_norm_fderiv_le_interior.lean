-- Prove2me | Theorems.hex_75.hex_74.Thm_FiniteEnergyPlane_norm_sub_le_of_norm_fderiv_le_interior
-- name    : FiniteEnergyPlane.norm_sub_le_of_norm_fderiv_le_interior
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T20:45:35.597366+00:00
-- url     : https://prove2.me/theorems/7574da7f-4c4f-548f-a3a2-0886d2a73963
-- title:
--   Lipschitz bound on a convex set from a derivative bound on its interior
-- statement:
--   Let $E,F$ be real normed spaces and $s\subseteq E$ a convex set with nonempty interior. Let $f:E\to F$ be continuous on $s$, differentiable at every interior point of $s$, with $\|Df(x)\|\le C$ for all $x$ in the interior of $s$. Then
--   $$\|f(x)-f(y)\|\le C\,\|x-y\|\qquad(x,y\in s).$$
--
--   Role: a Lipschitz bound on a convex set, including its boundary points, from a derivative bound on its interior.
--
--   **Formalization Note** $Df$ is `fderiv ℝ f`; the interior is `interior s`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology

namespace FiniteEnergyPlane

/-- Lipschitz bound on a convex set from a derivative bound in its interior. Let `s` be convex with
nonempty interior and `f` continuous on `s`, differentiable at each interior point with `‖Df‖ ≤ C` there.
Then `‖f x - f y‖ ≤ C ‖x - y‖` for all `x, y ∈ s`. -/
theorem norm_sub_le_of_norm_fderiv_le_interior {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (s : Set E)
    (hs : Convex ℝ s) (hs' : (interior s).Nonempty) (hf : ContinuousOn f s) (C : ℝ)
    (hd : ∀ x ∈ interior s, DifferentiableAt ℝ f x ∧ ‖fderiv ℝ f x‖ ≤ C) :
    ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ C * ‖x - y‖ := by
  sorry

end FiniteEnergyPlane
