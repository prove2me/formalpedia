-- Prove2me | Theorems.hex_a0.hex_f9.Thm_PriorAgnosticAgg_RegGen_power_mean_le4_eq
-- name    : PriorAgnosticAgg.RegGen_power_mean_le4_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:16:12.313582+00:00
-- url     : https://prove2.me/theorems/a0f9d307-1864-5a61-9013-c9d8e3960129
-- title:
--   Power means $M_p$, $1\le p\le4$, are general-minimax
-- statement:
--   **Power means $M_p$ with $1\le p\le4$ are general-minimax.** For the power mean
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p},$$
--   we have $R_{\mathrm{Gen}}(M_p)=\tfrac14$ for every $p\in[1,4]$. Here $R_{\mathrm{Gen}}$ is the worst-case regret over all binary-state information structures (Section 4.2), and $\tfrac14$ is its minimax value (Corollary 4.2).
--
--   This extends the earlier range $p\in[1,3]$. The cutoff $p=4$ is sharp in the sense that parity structures make $R_{\mathrm{Gen}}(M_p)>\tfrac14$ for every $p>4$ (a second-order expansion), and this is proved for $p\ge5$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`).
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_le4_eq (p : ℝ) (hp : p ∈ Set.Icc (1:ℝ) 4) :
    RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) = ((1 / 4 : ℝ) : EReal) := by sorry
end PriorAgnosticAgg
