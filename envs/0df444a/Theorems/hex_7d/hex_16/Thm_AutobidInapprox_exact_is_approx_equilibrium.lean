-- Prove2me | Theorems.hex_7d.hex_16.Thm_AutobidInapprox_exact_is_approx_equilibrium
-- name    : AutobidInapprox.exact_is_approx_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:31:06.487455+00:00
-- url     : https://prove2.me/theorems/7d165cca-3120-55b8-a4ed-339f675fe7b4
-- title:
--   Every autobidding equilibrium is a $\beta$-approximate equilibrium
-- statement:
--   Exact autobidding equilibria are approximate ones. This makes precise the first half of Remark 2.7: every exact equilibrium (Definition 2.1) is a $\beta$-approximate equilibrium (Definition 2.5).
--
--   Let $I$ be a valid autobidding instance (nonnegative values $v_{ij}$, $M\ge1$) with at least one autobidder and no reserve prices or signals. Let $\beta\ge0$. If $(\boldsymbol m,\boldsymbol x)$ is an autobidding equilibrium of $I$, then $(\boldsymbol m,\boldsymbol x)$ is a $\beta$-approximate autobidding equilibrium of $I$:
--
--   1. if $x_{ij}>0$, then $m_iv_{ij}\ge(1-\beta)\,m_{i'}v_{i'j}$ for all $i'$;
--   2. $\sum_i x_{ij}=1$ for every item $j$;
--   3. $\sum_j x_{ij}v_{ij}\ge(1-\beta)\sum_j x_{ij}p_{ij}$ for every $i$;
--   4. $\sum_j x_{ij}v_{ij}\le(1+\beta)\sum_j x_{ij}p_{ij}$ whenever $m_i\neq M$.
--
--   Here $p_{ij}=\max_{i'\ne i}m_{i'}v_{i'j}$ is the second price. Consequently, every lower bound on the quality of approximate equilibria (for example, any hardness result phrased for $\beta$-approximate equilibria) applies a fortiori to exact ones. Approximate equilibria form a relaxation, which is the setting of Section 4.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Definition 2.1 (p. 8), Definition 2.5 and Remark 2.7 (p. 9)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Exact equilibria are approximate equilibria** (arXiv:2602.09110v1, Definitions 2.1 and 2.5,
Remark 2.7, p. 9). On a valid instance without reserve prices and with at least one autobidder,
every autobidding equilibrium is a `β`-approximate autobidding equilibrium for every
`β ≥ 0`. -/
theorem exact_is_approx_equilibrium {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ0 : 0 ≤ β)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x) :
    I.IsApproxEquilibrium β m x := by sorry

end AutobidInapprox
