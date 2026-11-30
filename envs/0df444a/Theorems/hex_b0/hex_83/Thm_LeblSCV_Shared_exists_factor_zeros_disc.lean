-- Prove2me | Theorems.hex_b0.hex_83.Thm_LeblSCV_Shared_exists_factor_zeros_disc
-- name    : LeblSCV.Shared.exists_factor_zeros_disc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:40.387808+00:00
-- url     : https://prove2.me/theorems/b083d4e6-eeaa-4aa1-83b6-48dcfb63e067
-- title:
--   Factoring out the zeros of a holomorphic function inside a circle
-- statement:
--   Let $0<\rho<R$ and let $h$ be holomorphic on the disc $\{w\in\mathbb C : |w|<R\}$ with no zeros on the circle $|w|=\rho$. Then there exist finitely many points $\alpha_1,\dots,\alpha_m$ with $|\alpha_i|<\rho$ (listed with multiplicity, possibly none) and a function $g$, holomorphic on $\{|w|<R\}$ and without zeros on the closed disc $\{|w|\le\rho\}$, such that
--   $$h(w)=\Big(\prod_{i=1}^{m}(w-\alpha_i)\Big)\,g(w)\qquad\text{for all } |w|<R .$$
--
--   The $\alpha_i$ are exactly the zeros of $h$ in the open disc $|w|<\rho$, each repeated according to its multiplicity. In the proof of the Weierstrass preparation theorem this is applied to $z_n\mapsto f(z',z_n)$ for each fixed $z'$; the polynomial $\prod_i (z_n-\alpha_i)$ is the Weierstrass polynomial and $g$ the unit.
--
--   **Formalization Note.** The zeros are recorded as a `Multiset ℂ`; the product is `(s.map (fun α => w - α)).prod`.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, proof of Theorem 6.2.3 (Weierstrass preparation theorem), pp. 170-172: the zeros of z_n -> f(z', z_n) in the disc, counted with multiplicity, and the factorization f = u P; standard one-variable fact (isolated zeros of finite order).

import Mathlib

namespace LeblSCV.Shared

theorem exists_factor_zeros_disc {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, h w ≠ 0) :
    ∃ (s : Multiset ℂ) (g : ℂ → ℂ), (∀ α ∈ s, α ∈ Metric.ball (0 : ℂ) ρ) ∧
      DifferentiableOn ℂ g (Metric.ball 0 R) ∧ (∀ w ∈ Metric.closedBall (0 : ℂ) ρ, g w ≠ 0) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) R, h w = (s.map (fun α => w - α)).prod * g w := by sorry

end LeblSCV.Shared
