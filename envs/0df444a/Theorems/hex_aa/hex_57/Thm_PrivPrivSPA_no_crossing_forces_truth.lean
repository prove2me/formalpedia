-- Prove2me | Theorems.hex_aa.hex_57.Thm_PrivPrivSPA_no_crossing_forces_truth
-- name    : PrivPrivSPA.no_crossing_forces_truth
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:47:36.578818+00:00
-- url     : https://prove2.me/theorems/aa57101a-f8dc-579b-8d1a-4aa0e27b1acf
-- title:
--   A bid that never crosses the rivals is truthful
-- statement:
--   Let the signals be independent uniform draws on $(a,b)$ and let bidder $i$ draw a bid $x$ from a kernel depending on $s_i$. Suppose that almost surely it never happens that all rival signals lie strictly between $x$ and $s_i$. Then $$\tau(t)=\delta_t\quad\text{for almost every own signal }t.$$ This identifies mixed deviations that preserve the winner in the strict-equilibrium argument.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Lemma 3.7, pp. 45–48, positive-probability comparisons between a signal and a deviating bid.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.no_crossing_forces_truth {N : ℕ} (a b : ℝ) (hab : a < b) (i : Fin N) (τ : Kernel ℝ ℝ) [IsMarkovKernel τ]
    (H : ∀ᵐ s ∂Measure.pi (fun _ : Fin N => uniformIoo a b), ∀ᵐ x ∂τ (s i),
      ¬ ((∀ j ≠ i, x < s j ∧ s j < s i) ∨ (∀ j ≠ i, s i < s j ∧ s j < x))) :
    ∀ᵐ t ∂uniformIoo a b, τ t = Measure.dirac t := by sorry
