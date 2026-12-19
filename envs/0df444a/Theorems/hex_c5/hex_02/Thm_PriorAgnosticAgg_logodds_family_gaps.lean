-- Prove2me | Theorems.hex_c5.hex_02.Thm_PriorAgnosticAgg_logodds_family_gaps
-- name    : PriorAgnosticAgg.logodds_family_gaps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T21:26:57.63792+00:00
-- url     : https://prove2.me/theorems/c5027326-41bb-5eb5-b668-aeb363ef20e4
-- title:
--   Log-odds families are strictly above the universal lower bounds (explicit gaps)
-- statement:
--   **Log-odds aggregators sit strictly above the universal lower bounds, with explicit gaps.** Let $f_\alpha$ be the log-odds aggregator of Definition 3.1 and $f^{\mu}_{\alpha,\gamma}$ the generalized log-odds aggregator of Definition 5.2, evaluated at the prior mean $\mu$ inferred from the marginals. Then:
--
--   1. **Known state space** $\Theta=\{0,1\}$ (Proposition 3.5 setting):
--   $$\inf_{\alpha\in[0,1]}R_{\{0,1\}}(f_\alpha)\ \ge\ \frac{5\sqrt5-11}{8}+4.7\cdot10^{-5};$$
--   2. **Unknown state space, conditional independence** (Theorem 3.2 setting):
--   $$\inf_{\alpha\in[0,1]}R_{\mathrm{CI}}(f_\alpha)\ \ge\ \frac{31}{1326}+2.1\cdot10^{-3};$$
--   3. **Known marginals** (Proposition 5.3 setting):
--   $$\inf_{\alpha\in[0,1]}\inf_{\gamma\in\mathbb R}R^{\mathrm M}_{\mathrm{CI}}\bigl(f^{\mu}_{\alpha,\gamma}\bigr)\ \ge\ \frac{5\sqrt5-11}{8}+2.1\cdot10^{-4}.$$
--
--   The constants $\frac{5\sqrt5-11}{8}\approx0.022542$ and $\frac{31}{1326}\approx0.023379$ are the universal lower bounds for every aggregator: Arieli et al. (2018) in the known-state setting, Theorem 5.1 with known marginals, and Theorem 3.4 without them.
--
--   Item 1 is the rigorous lower half of the displayed estimate after Proposition 3.5,
--   $$\inf_{\alpha\in[0,1]}\mathrm{Reg}_{\Pi_{\mathrm{CI}}}[f_\alpha]-\frac{5\sqrt5-11}{8}\approx6\times10^{-5}:$$
--   the gap is positive, at least $4.7\cdot10^{-5}$. Together with Proposition 3.5, this places it in $[4.7,5.7]\cdot10^{-5}$. Items 2 and 3 show that the one- and two-parameter log-odds families cannot close the gap to the general lower bounds in the other two settings either.
--
--   **Formalization Note** Each item is stated in `EReal` with the same classes as `proposition_3_5`, `theorem_3_2` and `proposition_5_3`.
-- source:
--   arXiv:2604.24517v2, displayed gap after Proposition 3.5 (p. 15); Theorems 3.2, 3.4, 5.1 and Proposition 5.3

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Definitions.hex_c1.hex_6c.Def_PriorAgnosticAgg_MarginalAgg
universe u

namespace PriorAgnosticAgg
theorem logodds_family_gaps :
    (((5 * Real.sqrt 5 - 11) / 8 + 47 / 1000000 : ℝ) : EReal) ≤
        ⨅ α ∈ Set.Icc (0:ℝ) 1, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) ∧
    ((31 / 1326 + 21 / 10000 : ℝ) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) ∧
    (((5 * Real.sqrt 5 - 11) / 8 + 21 / 100000 : ℝ) : EReal) ≤
        ⨅ α ∈ Set.Icc (0:ℝ) 1, ⨅ γ : ℝ,
          RegM.{u} (fun P₁ _ => fAlphaGamma α γ (∫ x, x ∂P₁)) Instance.IsCI := by sorry
end PriorAgnosticAgg
