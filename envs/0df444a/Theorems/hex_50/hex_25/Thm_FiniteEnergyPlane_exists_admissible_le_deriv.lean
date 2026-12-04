-- Prove2me | Theorems.hex_50.hex_25.Thm_FiniteEnergyPlane_exists_admissible_le_deriv
-- name    : FiniteEnergyPlane.exists_admissible_le_deriv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T18:00:12.623297+00:00
-- url     : https://prove2.me/theorems/50254284-61cb-5976-86b6-d509ebd03517
-- title:
--   An admissible energy test function with derivative bounded below on (-1, 1)
-- statement:
--   There is a function $\varphi:\mathbb{R}\to\mathbb{R}$ in Hofer's admissible class $\Sigma$ (smooth, nondecreasing, with values in $[0,1]$) and a constant $c>0$ such that $\varphi'(t)\ge c$ for all $|t|<1$.
--
--   Role: a fixed test function for lower bounds on Hofer's energy $\sup_{\varphi\in\Sigma}\int u^*d(\varphi(a)\lambda)$ on regions where the $\mathbb{R}$-coordinate $a$ stays in $(-1,1)$.
--
--   **Formalization Note** The admissible class is `Admissible` from `Def_FiniteEnergyPlane_Setting`; the derivative is `deriv φ t`.
-- source:
--   Standard; H. Hofer, Invent. Math. 114 (1993), Section 3 (the class Σ in the energy)

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- There is an admissible function in Hofer's energy (smooth, nondecreasing, with values in
`[0, 1]`) whose derivative is bounded below by a positive constant on `(-1, 1)`. -/
theorem exists_admissible_le_deriv :
    ∃ φ : ℝ → ℝ, Admissible φ ∧ ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| < 1 → c ≤ deriv φ t := by
  sorry

end FiniteEnergyPlane
