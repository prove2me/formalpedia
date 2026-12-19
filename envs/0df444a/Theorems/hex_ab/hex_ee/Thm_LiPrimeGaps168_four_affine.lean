-- Prove2me | Theorems.hex_ab.hex_ee.Thm_LiPrimeGaps168_four_affine
-- name    : LiPrimeGaps168.four_affine
-- status  : Open
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:02:26.858908+00:00
-- url     : https://prove2.me/theorems/abeee579-1401-53bb-8eaf-34b5463a097e
-- title:
--   Four affine correlations of normalized Kloosterman sums
-- statement:
--   For a prime $p$, put $e_p(x)=\exp(2\pi i x/p)$ for integer representatives. Set $U_p(0)=0$ and, for $z\ne0$, let
--   $$U_p(z)=p^{-1/2}\sum_{u\in\mathbb F_p^\times}e_p(u+z/u).$$
--   Prove there is a constant $K\ge0$ such that for every prime $p$ and $a,b,r,s,m,n\in\mathbb F_p$ with $abmn\ne0$, $as\ne br$ and $m\ne n$, we have
--   $$\left|\sum_{k\in\mathbb F_p}V_m(k)\overline{V_n(k)}\right|\le K\sqrt p,$$
--   where $V_d(k)=\overline{U_p((r+ak)/d)}U_p((s+bk)/d)$.
-- source:
--   Xinrui Li, Prime gaps of at most 168 from a 37-dimensional sieve, https://github.com/Clrs17/PrimeGaps168/blob/8266961432afddb5f3d1d590947f21d868b82616/paper/main.pdf, Appendix A, Input A.3, equation (65), p. 47

import Mathlib

namespace LiPrimeGaps168
theorem four_affine :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p : ℕ) [Fact p.Prime],
      let U := fun z : ZMod p => if z = 0 then (0 : ℂ) else
        (∑ u : (ZMod p)ˣ, ZMod.stdAddChar ((u : ZMod p) + z / (u : ZMod p))) /
        (Real.sqrt p : ℂ)
      ∀ a b r s m n : ZMod p, a ≠ 0 → b ≠ 0 → a*s ≠ b*r →
        m ≠ 0 → n ≠ 0 → n ≠ m →
        ‖∑ k : ZMod p, star (U ((r+a*k)/m)) * U ((s+b*k)/m) *
          star (star (U ((r+a*k)/n)) * U ((s+b*k)/n))‖ ≤ K * Real.sqrt p := by sorry
end LiPrimeGaps168
