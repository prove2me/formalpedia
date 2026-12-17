-- Prove2me | Theorems.hex_6d.hex_65.Thm_PrivPrivSPA_average_tieWeightedLaw
-- name    : PrivPrivSPA.average_tieWeightedLaw
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:26:26.312362+00:00
-- url     : https://prove2.me/theorems/6d650aaf-2da8-5347-9ec9-fb9fb5f7e77b
-- title:
--   Averaging the designated-winner priors recovers the original prior
-- statement:
--   Let $\widehat\lambda^{(i)}$ be the value law conditional on designating bidder $i$ a winner, with ties broken uniformly. Under an exchangeable prior the mixture satisfies $$\frac1N\sum_i\widehat\lambda^{(i)}=\lambda.$$ This verifies the value marginal in the local-to-global construction.
-- source:
--   Liu, Tang, Wang and Zhang, https://arxiv.org/pdf/2604.24530v2, proof of Lemma 3.6, pp. 28–29, first marginal identity.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.average_tieWeightedLaw {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) :
    (N : ℝ≥0∞)⁻¹ • ∑ i, tieWeightedLaw P i = P.law := by sorry
