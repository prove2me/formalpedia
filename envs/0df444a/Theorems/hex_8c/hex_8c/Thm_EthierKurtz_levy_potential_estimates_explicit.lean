-- Prove2me | Theorems.hex_8c.hex_8c.Thm_EthierKurtz_levy_potential_estimates_explicit
-- name    : EthierKurtz.levy_potential_estimates_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:57.03091+00:00
-- url     : https://prove2.me/theorems/8c8c7420-af53-41f0-ba6e-05b220bf6ca5
-- title:
--   Space–time potential estimates for $\partial_t+A_0-\lambda$ with exponent $p=d+3$
-- statement:
--   Let $a_0$ be a symmetric linear map on $\mathbb R^d$ with $\langle u,a_0u\rangle\ge c|u|^2$ for some $c>0$, and write $A_0=\tfrac12\sum_{i,j}(a_0)_{ij}\partial_{ij}$ for the constant-coefficient diffusion operator acting in $x$. For $\lambda\ge1$ and $h\in C_c^\infty(\mathbb R\times\mathbb R^d)$ consider the space–time resolvent equation
--   $$\partial_t u+A_0u-\lambda u=-h\qquad\text{on }\mathbb R\times\mathbb R^d .$$
--
--   **Statement.** Let $p=d+3$. There are constants $C_1,C_2,C\ge0$, $e>0$ (depending only on $a_0$, $c$, $d$) such that for every $\lambda\ge1$ and every $h\in C_c^\infty(\mathbb R\times\mathbb R^d)$ there is a solution $u\in C^\infty(\mathbb R\times\mathbb R^d)$ whose derivatives up to order $3$ are bounded, satisfying
--
--   1. the sup bound $\ \sup|u|\le C\lambda^{-e}\|h\|_{L^p}$;
--   2. the gradient bound $\ \|\nabla_xu\|_{L^p}\le C_1\lambda^{-1/2}\|h\|_{L^p}$;
--   3. a second-order bound by a single function $H\ge0$ with $\|H\|_{L^p}\le C_2\|h\|_{L^p}$: $|\partial_{ij}u(t,x)|\le H(t,x)$ for all $i,j$, and the first-order Taylor remainder is controlled at the base point,
--   $$|u(t,x+y)-u(t,x)-\nabla_xu(t,x)\cdot y|\le |y|^2H(t,x)\qquad(|y|\le1).$$
--
--   Here $L^p$ is taken over $\mathbb R\times\mathbb R^d$. Items 2 and the bound on $\partial_{ij}u$ are the parabolic Calderón–Zygmund estimates for the heat resolvent. The Taylor-remainder bound at the base point (obtained for $p>d$ from a local Morrey inequality and the Hardy–Littlewood maximal theorem) is what controls the small-jump part of a Lévy-type operator whose jump measure depends on $x$ only measurably. Item 1 needs $p>(d+2)/2$.
--
--   This is the variant of the potential estimates in which the integrability exponent is fixed to $p=d+3$, independent of $a_0$; it is needed when several frozen coefficients $a_0$ must be used with one common exponent (localization of Krylov estimates).
--
--   **Formalization Note.** The equation is stated pointwise with `deriv` in $t$ and `EthierKurtz.diffusionOperator (fun _ => a₀) (fun _ => 0)` in $x$; boundedness of derivatives is `‖iteratedFDeriv ℝ k u z‖ ≤ B` for $k\le3$.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 8, Section 3, proof of Theorem 3.3 (pp. 379–380); D. W. Stroock and S. R. S. Varadhan, Multidimensional Diffusion Processes, Springer 1979, Chapter 7 (Lemma 7.1.1, L^p estimates for the space–time Gaussian potential); D. W. Stroock, Z. Wahrsch. verw. Gebiete 32 (1975) 209–244 (estimates for the jump part); E. M. Stein, Singular Integrals, Ch. I §1.3 (maximal theorem).

import Definitions.hex_1b.hex_28.Def_EthierKurtz_diffusionOperator

open MeasureTheory Filter
open scoped NNReal Topology ContDiff ENNReal

theorem EthierKurtz.levy_potential_estimates_explicit (d : ℕ) [NeZero d]
    (a₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (c : ℝ) (hc : 0 < c)
    (hsym₀ : ∀ u v, inner ℝ (a₀ u) v = inner ℝ u (a₀ v))
    (hell₀ : ∀ u, c * ‖u‖ ^ 2 ≤ inner ℝ u (a₀ u)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∃ C e : ℝ, 0 ≤ C ∧ 0 < e ∧
    ∀ lam : ℝ, 1 ≤ lam →
    ∀ h : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h →
    ∃ u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ u ∧
      (∃ B : ℝ, ∀ k : ℕ, k ≤ 3 → ∀ z, ‖iteratedFDeriv ℝ k u z‖ ≤ B) ∧
      (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        deriv (fun s => u (s, x)) t +
          EthierKurtz.diffusionOperator (fun _ => a₀) (fun _ => 0) (fun y => u (t, y)) x -
          lam * u (t, x) = - h (t, x)) ∧
      (∀ z, ENNReal.ofReal |u z| ≤
        ENNReal.ofReal (C * lam ^ (-e)) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume) ∧
      eLpNorm (fun z : ℝ × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (fun x => u (z.1, x)) z.2‖)
          (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤
        ENNReal.ofReal (C₁ / Real.sqrt lam) * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume ∧
      ∃ H : ℝ × EuclideanSpace ℝ (Fin d) → ℝ, Measurable H ∧ (∀ z, 0 ≤ H z) ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
          |fderiv ℝ (fun y => fderiv ℝ (fun y' => u (t, y')) y (EuclideanSpace.single j 1)) x
            (EuclideanSpace.single i 1)| ≤ H (t, x)) ∧
        (∀ (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)), ‖y‖ ≤ 1 →
          |u (t, x + y) - u (t, x) - fderiv ℝ (fun x' => u (t, x')) x y| ≤ ‖y‖ ^ 2 * H (t, x)) ∧
        eLpNorm H (ENNReal.ofReal ((d : ℝ) + 3)) volume ≤ ENNReal.ofReal C₂ * eLpNorm h (ENNReal.ofReal ((d : ℝ) + 3)) volume := by
  sorry
