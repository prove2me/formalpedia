-- Prove2me | Theorems.hex_b2.hex_4a.Thm_CasiniHuerta_Current_infrared_fixed_point
-- name    : CasiniHuerta.Current.infrared_fixed_point
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:32:44.174057+00:00
-- url     : https://prove2.me/theorems/b24a0b75-5f74-5d92-a5ea-d7954067debe
-- title:
--   Eq. (21) — an infrared fixed point gives $C\ge0$ and $F - C\to0$; at fixed points $C = F\ge0$
-- statement:
--   Let $D\ge2$.
--
--   1. Let $F, G$ be differentiable on $(0,\infty)$, and let the bi-current (15) be conserved (14) and positive on the light cone (17), as in the C-theorem (20). If there is an infrared fixed point, that is, $F(l)$ and $G(l)$ have finite limits as $l\to\infty$, then
--   $$C(l)\ge0\quad\text{for every } l>0 \qquad (21)$$
--   and $\lim_{l\to\infty}\big(F(l) - C(l)\big) = 0$.
--   2. At a fixed point, where $F\equiv f$ and $G\equiv g$ are constants satisfying (16) and $2f\ge g\ge0$ (18), one has $C = g - f = f\ge0$.
--
--   Thus $C$ starts at its ultraviolet value and decreases to a nonnegative infrared value, at which $G$ has caught up with $2F$.
--
--   Differences from the source:
--   - reading: the existence of an infrared fixed point → F and G have finite limits as l → ∞; reason: a fixed point is where F and G become constant; G_∞ = 2F_∞ is then derived from (16), not assumed
--   - encoding: (21) 'for any l'; F, G differentiated freely → for every l > 0; F, G differentiable at every l > 0; reason: C is a function of l > 0; derivatives are otherwise undefined
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 5 (PDF 5), Eq. (21) and the paragraphs before and after Eq. (20)

import Mathlib
import Definitions.hex_16.hex_bc.Def_CasiniHuerta_Current_biCurrent
import Definitions.hex_cc.hex_d1.Def_CasiniHuerta_Current_cFunction

open Filter Topology

namespace CasiniHuerta.Current

/-- arXiv:0812.1773v2, Eq. (21) and the preceding paragraph, p. 5 (PDF 5). Let `D ≥ 2`.
1. Under the hypotheses of the C-theorem (Eq. (20): `F, G` differentiable on `(0, ∞)`, the
   bi-current (15) conserved (14) and positive on the future light cone (17)), if moreover there is
   an infrared fixed point (`F` and `G` have finite limits as `l → ∞`), then `C(l) ≥ 0` for every
   `l > 0` (21) and `lim_{l→∞} (F(l) - C(l)) = 0`.
2. At a fixed point (`F = f`, `G = g` constant, satisfying (16) and `2f ≥ g ≥ 0` (18)),
   `C = g - f = f ≥ 0`. -/
theorem infrared_fixed_point (D : ℕ) [NeZero D] (hD : 2 ≤ D) :
    (∀ F G : ℝ → ℝ, (∀ l : ℝ, 0 < l → DifferentiableAt ℝ F l) →
      (∀ l : ℝ, 0 < l → DifferentiableAt ℝ G l) →
      IsConserved D F G → IsLightConePositive D F G →
      (∃ a : ℝ, Tendsto F atTop (𝓝 a)) → (∃ b : ℝ, Tendsto G atTop (𝓝 b)) →
      (∀ l : ℝ, 0 < l → 0 ≤ cFunction F G l) ∧
        Tendsto (fun l => F l - cFunction F G l) atTop (𝓝 0)) ∧
    (∀ f g : ℝ, ConservationODE D (fun _ => f) (fun _ => g) → g ≤ 2 * f → 0 ≤ g →
      g - f = f ∧ 0 ≤ f) := by sorry

end CasiniHuerta.Current
