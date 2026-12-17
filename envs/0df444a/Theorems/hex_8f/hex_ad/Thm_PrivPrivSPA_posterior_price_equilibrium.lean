-- Prove2me | Theorems.hex_8f.hex_ad.Thm_PrivPrivSPA_posterior_price_equilibrium
-- name    : PrivPrivSPA.posterior_price_equilibrium
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:54:41.658953+00:00
-- url     : https://prove2.me/theorems/8fad30f7-c5f4-5700-b7df-71082304f0d6
-- title:
--   Posterior price inequalities imply efficient equilibrium
-- statement:
--   Suppose there is almost surely a unique highest signal. Signals belong to the bid space, truthful bids obey the posterior bid restriction, and the signal winner $k$ has maximal value almost surely. Assume that the posterior means $x_i(s)$ satisfy
--   $$x_k(s)\ge\operatorname{secmax}(s),\qquad x_j(s)\le s_k\quad(j\ne k).$$
--   Then truthful bidding is an efficient Bayes Nash equilibrium.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix C, verification of the incentives in Theorem 5.1, pp. 31–32.

import Definitions.hex_31.hex_c2.Def_PrivPrivSPA_Auction
import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
variable {N : ℕ} {P : SymPrior N}

theorem PrivPrivSPA.posterior_price_equilibrium {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (I : RealInfo P)
    (huniq : ∀ᵐ s ∂I.sigLaw, ∃ i, IsUniqueTop s i)
    (hbd : ∀ᵐ s ∂I.sigLaw, ∀ i, s i ∈ Set.Icc 0 P.vbar)
    (hadm : ∀ i, I.BidRestricted i (truthful N P.vbar i)) (hWD : WinnerDominanceUniqueTop I)
    (hmean : ∀ᵐ s ∂I.sigLaw, ∀ k, IsUniqueTop s k →
      secmax s ≤ interim (postOf I.π) s k ∧ ∀ j ≠ k, interim (postOf I.π) s j ≤ s k) :
    I.IsBNE (truthful N P.vbar) ∧ I.IsEfficient (truthful N P.vbar) := by sorry
