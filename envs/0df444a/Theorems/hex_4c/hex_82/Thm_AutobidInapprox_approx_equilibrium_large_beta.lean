-- Prove2me | Theorems.hex_4c.hex_82.Thm_AutobidInapprox_approx_equilibrium_large_beta
-- name    : AutobidInapprox.approx_equilibrium_large_beta
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:47:49.57087+00:00
-- url     : https://prove2.me/theorems/4c829be5-cfe3-536b-a7d4-8031a8cef78d
-- title:
--   For $\beta\ge1$ every allocation is a $\beta$-approximate equilibrium
-- statement:
--   Definition 2.5 imposes no constraint once the slack reaches $1$.
--
--   Let $I$ be a valid autobidding instance (values $v_{ij}\ge0$, $M\ge1$) and let $\beta\ge1$. Then for every allocation $\boldsymbol y$ (with $y_{ij}\in[0,1]$ and $\sum_iy_{ij}=1$ for every item $j$), the pair
--   $$(\boldsymbol m,\boldsymbol y)\quad\text{with}\quad m_i=M\ \text{for all } i$$
--   is a $\beta$-approximate autobidding equilibrium of $I$.
--
--   The reasons are as follows. With $1-\beta\le0$, the near-top-winner condition and the approximate RoS condition hold automatically, since bids, prices and values are nonnegative. Approximate maximal pacing is void because every multiplier equals $M$.
--
--   In particular, for $\beta\ge1$ the welfare-optimal allocation is itself an approximate equilibrium, so the approximation problem becomes trivial. This complements the bound $(1-\beta)\,\mathrm{LWel}(\boldsymbol y)\le(2-\beta)\,\mathrm{LWel}(\boldsymbol x)$, which becomes vacuous at $\beta=1$. It explains why the slack in Definition 2.5 (and in Definition 4.1) is taken small.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 2.5 (p. 9), Items 1, 4, 5 with beta >= 1

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Definition 2.5 degenerates for `β ≥ 1`** (arXiv:2602.09110v1, Definition 2.5, p. 9). On a
valid instance, if `β ≥ 1` then every allocation `y`, together with the multipliers `m ≡ M`, is a
`β`-approximate autobidding equilibrium. In particular the welfare-optimal allocation is then an
approximate equilibrium, so the slack must satisfy `β < 1` for approximate equilibria to carry
any constraint. -/
theorem approx_equilibrium_large_beta {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hV : I.Valid) (β : ℝ) (hβ : 1 ≤ β) (y : N → S → ℝ) (hy : IsAllocation y) :
    I.IsApproxEquilibrium β (fun _ => I.M) y := by sorry

end AutobidInapprox
