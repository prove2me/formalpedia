-- Prove2me | Theorems.hex_56.hex_31.Thm_QuantileDisclosure_theorem_4_2
-- name    : QuantileDisclosure.theorem_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:11.476007+00:00
-- url     : https://prove2.me/theorems/563183bb-2d8c-5339-937e-ca1ce3ca884f
-- title:
--   Theorem 4.2 — optimal robust disclosure design and exact profile formula
-- statement:
--   For every $K\ge1$, Rdd over all K-quantile policies and $\mathcal H$ has value $\Gamma^*_K$, attained by the recursively defined unique optimal profile. Every profile $Q$ has ratio exactly the max-over-bins expression.
--
--   Differences from the source:
--   - generalization: the optimal profile is specified but uniqueness is implicit → the optimal profile is explicitly unique; reason: equality through the recursion forces every threshold
--   - encoding: real nonnegative expectations → extended-nonnegative Lebesgue integrals with $0/0=0$; reason: preserves all ratios and prevents non-integrability defaults
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: the printed (non-unique) K-Quantile Partition kernel conditions → the comonotone generalized-inverse policy (uniform u, omega = F^{-1}(u), signal = bin of u); reason: the construction every proof uses; well defined at atoms, where the printed conditions are not unique
-- source:
--   arXiv:2602.01066v1, Theorem 4.2, p. 17 (PDF 17)

import Definitions.hex_e7.hex_2b.Def_QuantileDisclosure_Fixed

open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Theorem 4.2 (p. 17), both clauses. -/
theorem theorem_4_2 (K : ℕ) (hK : 0 < K) :
    ∃ (Γ : ℝ) (Qstar : Fin (K + 1) → ℝ),
      IsGammaStar K Γ ∧
      (∀ Γ' : ℝ, IsGammaStar K Γ' → Γ' = Γ) ∧
      IsOptimalProfile K Γ Qstar ∧
      rdd (KQuantilePolicies K hK) H = ENNReal.ofReal Γ ∧
      (∃ Φ : DisclosurePolicy,
        IsKQuantilePolicy hK Qstar Φ ∧ gamma Φ H = ENNReal.ofReal Γ) ∧
      (∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q Φ →
          gamma Φ H = ENNReal.ofReal (maxBinRatio K Q)) ∧
      ∀ (Q : Fin (K + 1) → ℝ) (Φ : DisclosurePolicy),
        IsKQuantilePolicy hK Q Φ →
        gamma Φ H = rdd (KQuantilePolicies K hK) H → Q = Qstar := by sorry

end QuantileDisclosure
