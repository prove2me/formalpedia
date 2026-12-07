-- Prove2me | Theorems.hex_84.hex_19.Thm_FiniteEnergyPlane_jtilde_sub_jtilde_eq_comp
-- name    : FiniteEnergyPlane.jtilde_sub_jtilde_eq_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T11:07:22.898637+00:00
-- url     : https://prove2.me/theorems/8419bbf3-ce3a-5ff6-93b8-73238d618c71
-- title:
--   Dependence of the symplectization structure on the complex structure
-- statement:
--   For any two fields $J,J':\mathbb R^{2n+2}\to\mathrm{End}(\mathbb R^{2n+2})$ and every $y$, with $x=\mathrm{proj}(y)$,
--   $$\tilde J_J(y)-\tilde J_{J'}(y)=\big(J(x)-J'(x)\big)\circ W(y),\qquad W(y)=\tilde J_{\mathrm{id}}(y)-\tilde J_{0}(y),$$
--   where $\tilde J_J$ is `Jtilde H J` and $\mathrm{id}$, $0$ denote the constant fields. In particular the factor $W(y)$ does not depend on $J$ or $J'$.
--
--   Role: isolates how the symplectization structure depends on the complex structure on $\xi$; used for derivative bounds of the Cauchy-Riemann operator in a chart, uniformly over complex structures close to a fixed one, in the Lemma 3.5 tree.
--
--   **Formalization Note**: an identity of continuous linear maps `V n →L[ℝ] V n`; `proj H y` is the radial projection, and the constant fields are `fun _ => ContinuousLinearMap.id ℝ (V n)` and `fun _ => 0`. No hypothesis on $H$, $J$, $J'$ is needed.
-- source:
--   U. Hryniewicz, Fast finite-energy planes in symplectizations and applications, Trans. AMS 364 (2012), Section 2.2

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

/-- Dependence of `J̃` on the complex structure. For any two fields `J, J'` of endomorphisms and every
`y`, the difference `J̃_J(y) - J̃_{J'}(y)` equals `(J(x) - J'(x)) ∘ W(y)` with `x = proj y`, where
`W(y) = J̃_{id}(y) - J̃_0(y)` does not depend on `J, J'` (here `id` and `0` denote the constant fields). -/
theorem jtilde_sub_jtilde_eq_comp {n : ℕ} (H : V n → ℝ) (J J' : V n → V n →L[ℝ] V n) (y : V n) :
    Jtilde H J y - Jtilde H J' y = (J (proj H y) - J' (proj H y)).comp
      (Jtilde H (fun _ => ContinuousLinearMap.id ℝ (V n)) y - Jtilde H (fun _ => 0) y) := by
  sorry

end FiniteEnergyPlane
