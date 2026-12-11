-- Prove2me | Theorems.hex_81.hex_29.Thm_GaussMixGated_ExactReal_sketch_second_moment
-- name    : GaussMixGated.ExactReal.sketch_second_moment
-- status  : Proved
-- author  : @mathandai2026
-- created : 2026-12-11T10:28:14.294263+00:00
-- url     : https://prove2.me/theorems/8129906d-bc2a-5b7b-b904-741897dad4d3
-- title:
--   Second moment of one jet sketch: $\mathbb E\,\|W(x)\|^2=J_F(x)$
-- statement:
--   Let $F:\mathbb R^n\to\mathbb R^r$ be a polynomial map, $q\ge0$, $v>0$ and $x\in\mathbb R^n$. Draw independent $g_1,\dots,g_q\sim N(0,I_n)$ and $\gamma_1,\dots,\gamma_q\sim N(0,1)$, and form the sketch (16)
--
--   $$W(x)=\sum_{h=0}^{q}\frac{v^{h/2}}{\sqrt{h!}}\,D^hF(x)[g_1,\dots,g_h]\prod_{\ell=h+1}^{q}\gamma_\ell ,\qquad J_F(x)=\sum_{h=0}^{q}\frac{v^h}{h!}\,\|D^hF(x)\|_F^2 .$$
--
--   Then
--
--   $$\mathbb E\,\|W(x)\|^2=J_F(x).$$
--
--   Proof idea: for $h<h'$ the cross term contains $\gamma_{h+1}$ to the first power, so it has mean zero. The diagonal terms give $\frac{v^h}{h!}\,\mathbb E\,\|D^hF(x)[g_1,\dots,g_h]\|^2=\frac{v^h}{h!}\,\|D^hF(x)\|_F^2$, because the $g_\ell$ are independent standard Gaussian vectors. Equivalently, $W(x)$ contracts an order-$q$ tensor $T_x$ with $\|T_x\|_F^2=J_F(x)$ against independent standard Gaussian blocks $(\gamma_\ell,g_\ell)$.
--
--   **Formalization Note**
--
--   - **Indices.** Lean indexes the blocks from $0$ (`Fin q`): the term of order $h$ uses $g_0,\dots,g_{h-1}$ and $\gamma_h,\dots,\gamma_{q-1}$, and its coefficient is $(\sqrt v)^h/\sqrt{h!}$, which equals $v^{h/2}/\sqrt{h!}$ for $v>0$.
--   - **Noise.** `sketchNoise n q` is the joint law of $(g_\ell)_\ell$ and $(\gamma_\ell)_\ell$, and `jet F q v x` is $J_F(x)$, with $\|D^hF(x)\|_F^2$ = `frobSq F h x`.
--   - **Expectation.** It is a lower Lebesgue integral of `ENNReal.ofReal ‖W(x)‖²`, so no integrability is presupposed.
--   - **No degree bound.** The identity holds for every polynomial map, so `F.DegLE q` is not assumed.
-- source:
--   Zheng, Xie, He, Learning Finite Gaussian Location Mixtures via Gated Moments and Posterior Covers, STOC 2027 submission #36 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/36.pdf, PDF p. 10 (printed p. 8), §3.2, the remark after (16): ‖T_x‖_F² = J_F(x) and E‖W(x)‖² = J_F(x); sketch (16) on PDF p. 9

import Mathlib
import Definitions.hex_d2.hex_07.Def_GaussMixGated_ExactReal_Jet

open MeasureTheory

namespace GaussMixGated.ExactReal

/-- Second moment of one sketch (16) (Zheng–Xie–He, STOC 2027 #36, PDF p. 10). The sketch `W(x)`
contracts an order-`q` tensor `T_x` against the independent blocks `(γ_ℓ, g_ℓ)`; the derivative orders
occupy disjoint support blocks, so `‖T_x‖_F² = J_F(x)` and `E ‖W(x)‖² = J_F(x)` at every gate
input `x`. -/
theorem sketch_second_moment {n r : ℕ} (F : PolyMap n r) (q : ℕ) (v : ℝ) (hv : 0 < v)
    (x : Fin n → ℝ) :
    ∫⁻ ρ, ENNReal.ofReal (sqNorm (sketch F q v ρ.1 ρ.2 x)) ∂sketchNoise n q =
      ENNReal.ofReal (jet F q v x) := by sorry

end GaussMixGated.ExactReal
