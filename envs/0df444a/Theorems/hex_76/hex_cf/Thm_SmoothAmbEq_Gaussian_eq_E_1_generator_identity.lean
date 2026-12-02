-- Prove2me | Theorems.hex_76.hex_cf.Thm_SmoothAmbEq_Gaussian_eq_E_1_generator_identity
-- name    : SmoothAmbEq.Gaussian.eq_E_1_generator_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:57:21.412777+00:00
-- url     : https://prove2.me/theorems/76cf83fc-8912-5531-a01f-1891ba242890
-- title:
--   (E.1): the generator applied to the exponential ansatz $g=-\frac1k e^{-ke^{r(T-t)}x+f(t,\beta)}$
-- statement:
--   Let $f(t,\beta)$ be a function that is differentiable in $t$ (within $[0,T]$) and twice differentiable in $\beta$. Put
--   $$g(t,x,\beta)=-\frac1k\exp\Big\{-ke^{r(T-t)}x+f(t,\beta)\Big\},$$
--   which is the exponential ansatz (5.8) when $f=f^z$ is the quadratic (5.9). Let $\mathcal A^{z,p}$ be the generator (5.7) of the inside system with drift $z$, evaluated at the action value $p$.
--
--   **Claim.** For every $z,p\in\mathbb R$, $t\in[0,T]$ and $x,\beta\in\mathbb R$,
--   $$\mathcal A^{z,p}g(t,x,\beta)=g(t,x,\beta)\Big\{f_t-ke^{r(T-t)}p(z-r)+\frac{\zeta(t)}{\sigma^2}(z-\beta)f_\beta+\frac12k^2e^{2r(T-t)}\sigma^2p^2+\frac12\frac{\zeta(t)^2}{\sigma^2}\big[f_{\beta\beta}+f_\beta^2\big]-ke^{r(T-t)}\zeta(t)p f_\beta\Big\},$$
--   where $f_t,f_\beta,f_{\beta\beta}$ are evaluated at $(t,\beta)$.
--
--   This is equation (E.1) in the proof of Lemma 5.3. Substituting $f=f^z$ from (5.9) and $p=\pi^*$ from (5.12), and sorting by the monomials $\beta^2,z\beta,z^2,\beta,z,1$, reduces the equation $\mathcal A^{z,\pi^*}g^z=0$ of (5.13) to the ODE system (5.10). Since the bracket is a quadratic polynomial in $p$ with leading coefficient $\frac12k^2e^{2r(T-t)}\sigma^2>0$, the identity also gives the quadratic dependence of the generator on the action that is used in (5.14).
--
--   **Formalization Note** The paper prints the factors $e^{-2r(T-t)}$ and $e^{-r(T-t)}$ in front of $\sigma^2\pi^{*2}$ and $\zeta\pi^*f_\beta$. Since $g_x=-ke^{r(T-t)}g$, the correct factors are $e^{2r(T-t)}$ and $e^{r(T-t)}$; the statement uses the corrected ones. The identity is stated for an arbitrary action value $p$, not only for $p=\pi^*(t,x,\beta)$. The time derivative in the generator is taken within $[0,T]$, as in the definition `gen`.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix E (Proof of Lemma 5.3), equation (E.1) [label equ:Acg], with the exponents e^{-2r(T-t)}, e^{-r(T-t)} corrected to e^{2r(T-t)}, e^{r(T-t)}; generator (5.7), ansatz (5.8)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix E, equation (E.1) (label `equ:Acg`), with the exponents corrected: for
`g(t, x, β) = -(1/k) exp{-k e^{r(T-t)} x + f(t, β)}` and any action `p`,
`𝒜^{z,p} g = g · {f_t - k e^{r(T-t)} p (z - r) + (ζ/σ²)(z - β) f_β + ½ k² e^{2r(T-t)} σ² p²
  + ½ (ζ²/σ²)[f_ββ + f_β²] - k e^{r(T-t)} ζ p f_β}`. -/
theorem eq_E_1_generator_identity (M : Model) (f : ℝ → ℝ → ℝ) (fβ : ℝ → ℝ)
    (z p t x β ft fββ : ℝ) (ht : t ∈ Icc 0 M.T)
    (hft : HasDerivWithinAt (fun s => f s β) ft (Icc 0 M.T) t)
    (hfβ : ∀ b, HasDerivAt (fun b' => f t b') (fβ b) b) (hfββ : HasDerivAt fβ fββ β) :
    gen M z p (fun s y b => -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * y + f s b))
        t x β
      = -(1 / M.k) * Real.exp (-M.k * Real.exp (M.r * (M.T - t)) * x + f t β) *
        (ft - M.k * Real.exp (M.r * (M.T - t)) * p * (z - M.r)
          + M.ζ t / M.σ ^ 2 * (z - β) * fβ β
          + 1 / 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - t)) * M.σ ^ 2 * p ^ 2
          + 1 / 2 * (M.ζ t ^ 2 / M.σ ^ 2) * (fββ + fβ β ^ 2)
          - M.k * Real.exp (M.r * (M.T - t)) * M.ζ t * p * fβ β) := by
  sorry

end SmoothAmbEq.Gaussian
