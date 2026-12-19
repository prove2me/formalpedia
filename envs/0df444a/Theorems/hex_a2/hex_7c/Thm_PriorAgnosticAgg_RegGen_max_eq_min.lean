-- Prove2me | Theorems.hex_a2.hex_7c.Thm_PriorAgnosticAgg_RegGen_max_eq_min
-- name    : PriorAgnosticAgg.RegGen_max_eq_min
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:49:35.834297+00:00
-- url     : https://prove2.me/theorems/a27caeb4-53df-5bc2-bd50-fd05514b33e0
-- title:
--   $R_{\mathrm{Gen}}(\max)=R_{\mathrm{Gen}}(\min)$ (and with states $\{0,1\}$)
-- statement:
--   **The minimum and the maximum have the same worst-case regret.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function over all binary-state information structures (Section 4.2 of the source), and $\mathrm{Reg}_{\{0,1\}}(f)$ the worst case over those with state space $\{0,1\}$. Then
--   $$R_{\mathrm{Gen}}(\max)=R_{\mathrm{Gen}}(\min),\qquad \mathrm{Reg}_{\{0,1\}}(\max)=\mathrm{Reg}_{\{0,1\}}(\min).$$
--
--   The reason is the relabeling symmetry: replacing the state $\theta$ by $1-\theta$ maps every information structure in either class to another one in the same class, turns each report $x_i$ into $1-x_i$, and maps an aggregator $f$ to its dual $1-f(1-x_1,1-x_2)$. The dual of $\min$ is $\max$. Combined with the bracket $[0.30097,\,0.301]$, both aggregators have one common worst-case value.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_max_eq_min :
    RegGen.{u} (fun x₁ x₂ => max x₁ x₂) = RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
    Reg.{u} (fun x₁ x₂ => max x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1)
      = Reg.{u} (fun x₁ x₂ => min x₁ x₂) (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
