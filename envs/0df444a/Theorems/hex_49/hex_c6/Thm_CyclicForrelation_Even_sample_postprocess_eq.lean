-- Prove2me | Theorems.hex_49.hex_c6.Thm_CyclicForrelation_Even_sample_postprocess_eq
-- name    : CyclicForrelation.Even.sample_postprocess_eq
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-11-27T22:00:59.82687+00:00
-- url     : https://prove2.me/theorems/49c662c8-ee07-4a32-8b3a-3c0da5d6cb52
-- title:
--   The sampling algorithm's postprocessing of its $kq$ answers equals the Cartesian estimator (28)
-- statement:
--   Let $X=(X_{j,i})_{j<k,\,i<q}$ be an array of points of $\mathbb F_2^n$ and let $f$ be an oracle tuple. Query $f_j$ at $X_{j,0},\dots,X_{j,q-1}$ for $j=0,\dots,k-1$, in this order, recording the $kq$ answers $a_{jq+i}=f_j(X_{j,i})$. Then the estimator computed from the answer list alone,
--   $$\frac{N^{k/2-1}}{q^k}\sum_{i\in[q]^k}\prod_{j}a_{jq+i_j}\,(-1)^{\sum_j X_{j,i_j}\cdot X_{j+1,i_{j+1}}},$$
--   coincides with the Cartesian estimator $\widetilde T_k$ of Eq. (28) evaluated on $(f,X)$.
--
--   This is the bookkeeping fact that the nonadaptive sampling algorithm of Theorem 10 really computes Eq. (28) from its $kq$ answers, and never evaluates an oracle at an unqueried point.
--
--   **Formalization Note** Signs are Booleans (`true` is $-1$), the cycle successor wraps around ($j+1$ taken mod $k$), and the answers are read with `List.getD` at index $jq+i_j$.
-- source:
--   Zhang–Shao, Exponential Quantum–Classical Query Separations for Cyclic Forrelation (STOC 2027 submission 333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf; arXiv:2610.41694), Section 3, proof of Theorem 10: estimator Eq. (28) and its kq-query implementation, pp. 16–18.

import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling

namespace CyclicForrelation.Even

/-- Reading the kq recorded answers in oracle-major order reproduces the Cartesian estimator
(28) evaluated on the sample array. -/
theorem sample_postprocess_eq (n k q : ℕ) (f : (Fin k × Cube n) → Bool) (X : SampleArray n k q) :
    samplePostprocess X ((sampleQueries X).map f) =
      cartesianEstimator (fun j x => f (j, x)) X := by sorry

end CyclicForrelation.Even
