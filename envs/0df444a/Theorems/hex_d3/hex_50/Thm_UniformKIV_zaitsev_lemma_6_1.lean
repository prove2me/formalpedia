-- Prove2me | Theorems.hex_d3.hex_50.Thm_UniformKIV_zaitsev_lemma_6_1
-- name    : UniformKIV.zaitsev_lemma_6_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:25:54.335723+00:00
-- url     : https://prove2.me/theorems/d350f4a2-a2ef-52ac-8757-79b5c4e51522
-- title:
--   Zaitsev's Lemma 6.1: Gaussian form of the conditional density of the last coordinate
-- statement:
--   There are absolute constants $c_0,\dots,c_4>0$ with the following property. Let $k=m+1\ge1$, let $\rho$ be a probability law on $\mathbb R^{k}$ with mean zero and $\|\xi\|\le a$ almost surely for $\xi\sim\rho$, where $a>0$, and assume its covariance matrix $\Sigma=E\{\xi\xi^\top\}$ is diagonal with $\Sigma_{11}\ge\dots\ge\Sigma_{kk}$. Let $n\ge1$, $\tau=a/\sqrt n$, $L=|\ln\tau|$, and assume
--
--   $$\tau\le c_1/k,\qquad \tau\le e^{-1},\qquad \beta^2\ge c_2\,k^3\tau^2L .$$
--
--   Let $p=p_{n,\rho,\beta}$ be the density of $S_n+\beta W$ (Gaussian-smoothed normalised sum), put $\sigma_j^2=\Sigma_{jj}+\beta^2$, $\sigma=\sigma_k$, and for $x'\in\mathbb R^{k-1}$ let
--
--   $$p'(x')=\int_{\mathbb R}p(x',s)\,ds$$
--
--   be the marginal density of the first $k-1$ coordinates. If $|x'_j|\le2\sigma_j L^{1/2}$ for $j<k$, then there is $a_k\in\mathbb R$ with
--
--   $$|a_k|\le c_0\,k\,\tau L$$
--
--   such that for all $|t|\le4\sigma L^{1/2}$ the conditional density $v(t)=p(x',t+a_k)/p'(x')$ satisfies
--
--   $$v(t)=\frac1{\sqrt{2\pi}\,\sigma}\exp\Big\{-\frac{t^2}{2\sigma^2}+\theta\Big(c_3\tau+c_4\frac{k^{3/2}\tau L^{1/2}}{\sigma}\Big(1+\frac{t^2}{\sigma^2}\Big)\Big)\Big\},\qquad |\theta|\le1 .$$
--
--   This is Zaitsev's Lemma 6.1: the conditional law of the last coordinate of the smoothed sum, given the others in the box $P'$, is after a small shift $a_k=E(\bar S_h,e_k)$ (the mean of the last coordinate under the conjugate law with $E\bar S'_{h'}=x'$) a Gaussian density $N(0,\sigma^2)$ up to a relative error. It is the input of the one-dimensional comparison in Lemma 6.2.
--
--   **Formalization Note.** The two smoothings $G_0$, $G$ of the source are merged into $\beta^2 I$; the density $p$ is the published definition `UniformKIV.smoothDensity` and $(x',s)$ is written with `Fin.snoc`. The representation with $|\theta|\le1$ is stated as the two inequalities obtained by multiplying through by $p'(x')$. The source's explicit constant $11.52$ in (6.2) is replaced by an absolute constant $c_0$, and the source's $k=1$ convention ($p'\equiv1$) is replaced by the marginal integral, which coincides with it after normalisation.
-- source:
--   A. Yu. Zaitsev, Estimates of the Lévy–Prokhorov distance in the multivariate central limit theorem for random variables with finite exponential moments, Teor. Veroyatn. Primen. 31(2) (1986) 246–265, Lemma 6.1, inequalities (6.2) and (6.3), p. 259 (conditional density p_k(x_k | x') = p(x)/p'(x') and its shift by a_k = E(S̄_h, e_k), pp. 258–259); under the standing conventions of §3 (p. 252) and (6.1) (p. 258), applied as in the proof of Theorem 1.1 (p. 264) to F G_0 with G_0 = N(0, d^2 I), d^2 = 8 b^2.

import Mathlib
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity

open MeasureTheory ProbabilityTheory UniformKIV

theorem UniformKIV.zaitsev_lemma_6_1 :
    ∃ c0 c1 c2 c3 c4 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin (m + 1), i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin (m + 1), i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / ((m + 1 : ℕ) : ℝ) →
      a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤
        β ^ 2 →
      ∀ x' : EuclideanSpace ℝ (Fin m),
        (∀ j : Fin m, |x' j| ≤ 2 * Real.sqrt (∫ y, y (Fin.castSucc j) ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ∃ ak : ℝ, |ak| ≤ c0 * ((m + 1 : ℕ) : ℝ) * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)| ∧
          ∀ t : ℝ, |t| ≤ 4 * Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2) *
              Real.sqrt |Real.log (a / Real.sqrt n)| →
            smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') (t + ak))) ≤
              (∫ s, smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') s))) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2))⁻¹ *
                Real.exp (-t ^ 2 / (2 * (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)) +
                  (c3 * (a / Real.sqrt n) + c4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    (a / Real.sqrt n) * Real.sqrt |Real.log (a / Real.sqrt n)| /
                    Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2) *
                    (1 + t ^ 2 / (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)))) ∧
            (∫ s, smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') s))) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2))⁻¹ *
                Real.exp (-t ^ 2 / (2 * (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)) -
                  (c3 * (a / Real.sqrt n) + c4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    (a / Real.sqrt n) * Real.sqrt |Real.log (a / Real.sqrt n)| /
                    Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2) *
                    (1 + t ^ 2 / (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)))) ≤
              smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') (t + ak))) := by sorry
