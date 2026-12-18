-- Prove2me | Theorems.hex_d2.hex_ed.Thm_QuantileDisclosure_lemma_4_3
-- name    : QuantileDisclosure.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:48.948666+00:00
-- url     : https://prove2.me/theorems/d2edd02e-cf4d-5841-94df-48bdfebacb8d
-- title:
--   Lemma 4.3 (corrected: boundary bin) — matching lower bounds
-- statement:
--   For a maximizing bin with $r^\dagger<K$ and $Q_{r^\dagger}<1$, some instance attains its bin expression exactly. For every maximizing bin with $Q_{r^\dagger}=1$ and every admissible $\varepsilon$, some instance has ratio strictly larger than $1+(Q_{r^\dagger}-Q_{r^\dagger-1})-\varepsilon$.
--
--   Differences from the source:
--   - correction: Case 1 for every $r^\dagger\in[K-1]$ → Case 1 also requires $Q_{r^\dagger}<1$; reason: $K=2,Q=(0,1,1)$ is a counterexample
--   - correction: Case 2 only when $r^\dagger=K$ → Case 2 for every maximizing bin with $Q_{r^\dagger}=1$; reason: later empty bins create the same boundary case and the proof applies
--   - reading: Assumption 1: v affine and increasing in quality → v affine and non-decreasing in quality (IsLinearValuation); reason: the paper uses theta(1-omega)+omega (Example 4.3, Lemma 4.3, Theorem C.1) and theta*omega+theta (footnote 6) as linear valuations, and both are constant in quality at a boundary type
--   - encoding: an arbitrary signal space Sigma → signals valued in the standard Borel space R, with a measurable Bayes-consistent posterior; the K-signal, singleton and full-information schemes embed through signal codes; reason: every standard Borel signal space embeds in R, and Opt is attained by full information (Corollary 3.6), so no instance changes
--   - encoding: the printed (non-unique) K-Quantile Partition kernel conditions → the comonotone generalized-inverse policy (uniform u, omega = F^{-1}(u), signal = bin of u); reason: the construction every proof uses; well defined at atoms, where the printed conditions are not unique
--   - encoding: real ratios Opt/Rev (or E_F h / E_G h) with an implicit zero convention → ratios in [0,infinity] with 0/0 = 0; reason: zero instances have numerator and denominator both zero and do not affect any supremum or infimum here
-- source:
--   arXiv:2602.01066v1, Lemma 4.3, pp. 18-20 (PDF 18-20)

import Definitions.hex_98.hex_5d.Def_QuantileDisclosure_Rdd

open MeasureTheory
open scoped ENNReal

namespace QuantileDisclosure

/-- arXiv:2602.01066v1, Lemma 4.3 (pp. 18--20), with the declared boundary repair. -/
theorem lemma_4_3 (K : ℕ) (hK : 0 < K) (Q : Fin (K + 1) → ℝ)
    (Φ : DisclosurePolicy) (hΦ : IsKQuantilePolicy hK Q Φ) (r : Fin K)
    (hrmax : binRatio Q r = maxBinRatio K Q) :
    ((r.1 + 1 < K ∧ Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ < 1) →
      ∃ (v : Valuation) (F D : ProbabilityMeasure Quality),
        IsLinearValuation v ∧
        optimalRevenue v F D / policyRevenue v F D Φ = ENNReal.ofReal (binRatio Q r)) ∧
    (Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ = 1 →
      ∀ ε : ℝ, 0 < ε →
        ε < Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ -
          Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩ →
        ∃ (v : Valuation) (F D : ProbabilityMeasure Quality),
          IsLinearValuation v ∧
          ENNReal.ofReal
              (1 + Q ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ -
                Q ⟨r.1, Nat.lt_trans r.2 (Nat.lt_succ_self K)⟩ - ε) <
            optimalRevenue v F D / policyRevenue v F D Φ) := by sorry

end QuantileDisclosure
