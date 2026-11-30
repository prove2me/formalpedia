-- Prove2me | Theorems.hex_5a.hex_bc.Thm_MathlibGap_abs_intervalIntegral_cos_le_of_deriv_ge
-- name    : MathlibGap.abs_intervalIntegral_cos_le_of_deriv_ge
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T16:16:53.439319+00:00
-- url     : https://prove2.me/theorems/5abcc697-eacd-4a0f-85ab-403597a57056
-- title:
--   First-derivative test: $\left|\int_a^b\cos\varphi\right|\le 2/\lambda$ when $\varphi'\ge\lambda>0$ and $\varphi''\ge0$
-- statement:
--   Let $a\le b$ and $\lambda>0$. Let $\varphi:\mathbb R\to\mathbb R$ be differentiable at every point of $[a,b]$ with derivative $\varphi'$, and let $\varphi'$ be differentiable there with a derivative $\varphi''$ that is continuous on $[a,b]$. If $\varphi''\ge0$ and $\varphi'\ge\lambda$ on $[a,b]$, then
--
--   $$\left|\int_a^b\cos\varphi(x)\,dx\right|\le\frac{2}{\lambda}.$$
--
--   This is the first-derivative test for oscillatory integrals, the integral analogue of the Kuzmin–Landau inequality. Writing $\cos\varphi=(\sin\varphi)'/\varphi'$ and integrating by parts, the boundary terms contribute at most $1/\varphi'(a)+1/\varphi'(b)$ and the remaining integral at most $1/\varphi'(a)-1/\varphi'(b)$, because $1/\varphi'$ is decreasing. Mathlib has no lemma of this form. It bounds the oscillating terms in mean values of Dirichlet polynomials and of $\zeta$ on the critical line.
-- source:
--   E. C. Titchmarsh, The Theory of the Riemann Zeta-Function, 2nd ed., Oxford 1986, Lemma 4.2 (there for $e^{iF}$ with $F'$ monotone, constant $4/m$); this is the real-part form with $\varphi''\ge0$.

import Mathlib

namespace MathlibGap

theorem abs_intervalIntegral_cos_le_of_deriv_ge {φ φ' φ'' : ℝ → ℝ} {a b lam : ℝ}
    (hab : a ≤ b) (hlam : 0 < lam)
    (hφ : ∀ x ∈ Set.Icc a b, HasDerivAt φ (φ' x) x)
    (hφ' : ∀ x ∈ Set.Icc a b, HasDerivAt φ' (φ'' x) x)
    (hc : ContinuousOn φ'' (Set.Icc a b))
    (h0 : ∀ x ∈ Set.Icc a b, 0 ≤ φ'' x)
    (hl : ∀ x ∈ Set.Icc a b, lam ≤ φ' x) :
    |∫ x in a..b, Real.cos (φ x)| ≤ 2 / lam := by sorry

end MathlibGap
