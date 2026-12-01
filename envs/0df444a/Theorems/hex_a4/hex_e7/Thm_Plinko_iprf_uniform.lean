-- Prove2me | Theorems.hex_a4.hex_e7.Thm_Plinko_iprf_uniform
-- name    : Plinko.iprf_uniform
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-30T23:22:43.758476+00:00
-- url     : https://prove2.me/theorems/a4e70f87-76bc-57b5-b47d-606ced17e8a2
-- title:
--   The ideal iPRF is a uniformly random function
-- statement:
--   Let $m\ge1$, let $R$ be a nonempty finite set and let $\mathrm{binom}$ be an exact binomial sampler for $c\le n$, $0<a<b\le m$. For a uniform permutation $\sigma$ of $[n]$ and an independent uniformly random function $F$ from tree nodes to $R$, the iPRF $x\mapsto S_{\kappa_F}(\sigma(x))$ is exactly a uniformly random function $[n]\to[m]$:
--   $$\Pr_{\sigma,F}\big[F_{(\sigma,\kappa_F)}=f\big]=m^{-n}\quad\text{for every } f:[n]\to[m].$$

import Definitions.hex_b2.hex_a6.Def_Plinko

namespace Plinko

/-- With a uniformly random permutation and ideal randomness for the tree sampler, the iPRF
`x ↦ S(κ, σ(x))` is exactly a uniformly random function `[n] → [m]`. -/
theorem iprf_uniform {n m : ℕ} [NeZero m] {R : Type*} [Fintype R] [Nonempty R]
    (binom : ℕ → ℕ → ℕ → R → ℕ) (hb : ExactBinomial R binom n m) (f : Fin n → Fin m) :
    prob (fun p : Equiv.Perm (Fin n) × (NodeIdx n m → R) =>
        iF p.1 (idealSplits binom p.2) = f) = 1 / (m : ℝ) ^ n := by
  sorry

end Plinko
