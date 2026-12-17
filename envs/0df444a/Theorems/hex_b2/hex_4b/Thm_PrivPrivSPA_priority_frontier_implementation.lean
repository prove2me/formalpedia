-- Prove2me | Theorems.hex_b2.hex_4b.Thm_PrivPrivSPA_priority_frontier_implementation
-- name    : PrivPrivSPA.priority_frontier_implementation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:05:31.031923+00:00
-- url     : https://prove2.me/theorems/b24bd3c5-5ffc-5fbf-bf6c-c12d71e37991
-- title:
--   Implementation by ordinary winner regions and a common-value branch
-- statement:
--   Fix an ordinary signal interval $(a,b)$ and an exceptional high signal $c>b$ for bidder $k$. Suppose the prior is the mixture of a common-value law of mean $c$ on the exceptional branch and designated-winner laws on the ordinary branch. In each ordinary region the designated winner has maximal value and mean at least $b$, and every rival has mean at most $a$. There is then an efficient private private equilibrium with revenue
--   $$(1-p)\mathbb E[\operatorname{secmax}(s)]+p\mathbb E[\max_{j\ne k}s_j],$$
--   where the expectations use independent ordinary interval draws. The exceptional-branch mean condition applies only when its probability $p$ is positive.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix C, proof of Theorem 5.1, pp. 31–32. Continuous ordinary-signal adaptation of the distinguished high-signal construction.

import Theorems.hex_30.hex_6a.Thm_PrivPrivSPA_priority_signal_law
import Theorems.hex_8f.hex_ad.Thm_PrivPrivSPA_posterior_price_equilibrium
import Theorems.hex_aa.hex_15.Thm_PrivPrivSPA_uniform_ac_winner_signal
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
open MeasureTheory.Measure
variable {N : ℕ}

theorem PrivPrivSPA.priority_frontier_implementation {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (k : Fin N) (a b c p : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) (hcP : c ≤ P.vbar) (hp : 0 ≤ p) (hp' : p < 1)
    (C : Measure (Fin N → ℝ)) (W : Fin N → Measure (Fin N → ℝ))
    [IsProbabilityMeasure C] [∀ i, IsProbabilityMeasure (W i)]
    (hprior : P.law = ENNReal.ofReal p • C + ENNReal.ofReal (1-p) • ((N:ℝ≥0∞)⁻¹ • ∑ i, W i))
    (hC : ∀ᵐ v ∂C, (∀ i j, v i = v j) ∧ ∀ i, v i ∈ Set.Icc 0 P.vbar)
    (hCmean : 0 < p → ∀ i, ∫ v, v i ∂C = c)
    (hW : ∀ i, ∀ᵐ v ∂W i, v i = maxv v ∧ ∀ j, v j ∈ Set.Icc 0 P.vbar)
    (hWmean : ∀ i, b ≤ ∫ v, v i ∂W i) (hLmean : ∀ i j, j ≠ i → (∫ v, v j ∂W i) ≤ a) :
    ∃ I : RealInfo P, I.IsPrivatePrivate ∧ I.IsBNE (truthful N P.vbar) ∧ I.IsEfficient (truthful N P.vbar) ∧
      I.revenue (truthful N P.vbar) =
        (1-p)*(∫ s, secmax s ∂Measure.pi (fun _ : Fin N => uniformIoo a b)) +
        p*(∫ s, ⨆ j : {j : Fin N // j ≠ k}, s j ∂Measure.pi (fun _ : Fin N => uniformIoo a b)) := by sorry
