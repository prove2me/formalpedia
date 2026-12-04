-- Prove2me | Theorems.hex_c2.hex_37.Thm_HoltzRH_fourth_power_quadrature
-- name    : HoltzRH.fourth_power_quadrature
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-04T13:08:11.841568+00:00
-- url     : https://prove2.me/theorems/c2375b35-d9d7-5d5e-9788-46eedbbf54be
-- title:
--   Holtz Lemma 2.1: fourth-power quadrature
-- statement:
--   **Lemma 2.1 (fourth-power quadrature).** Let $d$ be a prime with $d \equiv 9239 \pmod{18480}$ and let $R_d$ be as in `HoltzRH`. Then the difference between the Mellin integral of $R_d$ and its sampling at fourth powers,
--   $$G(s) = \int_1^\infty R_d(y)\, y^{-s}\, dy \;-\; \sum_{j \ge 1} 4 j^{3-4s} R_d(j^4) \qquad (\operatorname{Re} s > 1),$$
--   extends to a holomorphic function on the half-plane $\operatorname{Re} s > \tfrac12$.
--
--   Formally: there is $G : \mathbb C \to \mathbb C$, complex-differentiable on $\{\operatorname{Re} s > \tfrac12\}$, that equals the expression above whenever $\operatorname{Re} s > 1$.
-- source:
--   O. Holtz, The Riemann Hypothesis for humans, arXiv:2612.03144, https://arxiv.org/abs/2612.03144, Lemma 2.1

import Definitions.hex_bb.hex_cc.Def_HoltzRH

namespace HoltzRH
theorem fourth_power_quadrature (d : Nat.Primes) (hd : (d : ℕ) % Q = 9239) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = (∫ y in Set.Ioi (1 : ℝ), (R d y : ℂ) * (y : ℂ) ^ (-s)) -
          ∑' j : ℕ, 4 * ((j + 1 : ℕ) : ℂ) ^ (3 - 4 * s) * (R d (((j + 1 : ℕ) : ℝ) ^ 4) : ℂ) := by
  sorry
end HoltzRH
