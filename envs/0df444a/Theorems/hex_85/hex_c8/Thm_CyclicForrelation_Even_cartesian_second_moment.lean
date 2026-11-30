-- Prove2me | Theorems.hex_85.hex_c8.Thm_CyclicForrelation_Even_cartesian_second_moment
-- name    : CyclicForrelation.Even.cartesian_second_moment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:22.901222+00:00
-- url     : https://prove2.me/theorems/85c8a4ad-dd21-5a68-aefc-32b21f566a3c
-- title:
--   U-statistic variance bound for the Cartesian estimator
-- statement:
--   Let $k\ge1$, $q\ge1$, and let $X_{j,i}$ ($0\le j<k$, $1\le i\le q$) be independent uniform points of $\mathbb F_2^n$. The Cartesian estimator (28),
--   $$\widetilde T_k=\frac{N^{k/2-1}}{q^k}\sum_{i_0,\dots,i_{k-1}=1}^q h(X_{0,i_0},\dots,X_{k-1,i_{k-1}}),$$
--   is unbiased for $T_k=N^{-k/2-1}\sum_x h(x)$, and
--   $$\mathbb E\big[(\widetilde T_k-T_k)^2\big]\le N^{k-2}\sum_{\emptyset\ne S\subseteq[k]}\frac{\|h_S\|_2^2}{q^{|S|}},$$
--   where $h_S$ averages $h$ uniformly over the coordinates outside $S$ and $\|\cdot\|_2^2$ is the uniform average over $G^S$.
--
--   The proof groups pairs of index tuples by the set $S$ of coordinates where they agree; for such a pair the expected product of the two summands is $\|h_S\|_2^2$, and exactly $q^k(q-1)^{k-|S|}$ pairs have overlap $S$.
--
--   **Formalization Note** $T_k$ is written in its finite-sum form `cyclicSum`; the expectation is the uniform average over all sample arrays.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, p. 17, the variance decomposition following Claim 11 (estimator (28)).

import Definitions.hex_8f.hex_4b.Def_CyclicForrelation_Even_sampling

namespace CyclicForrelation.Even

/-- The U-statistic variance decomposition on p. 17: for q ≥ 1 samples per oracle, the
Cartesian estimator (28) has mean T_k (in its finite-sum form) and
E[(T̃ - T_k)²] ≤ N^(k-2) Σ_{∅ ≠ S ⊆ [k]} ‖h_S‖₂² / q^|S|. -/
theorem cartesian_second_moment (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (f : OracleTuple n k) :
    (∑ X : SampleArray n k q, (cartesianEstimator f X - cyclicSum f) ^ 2) /
        (Fintype.card (SampleArray n k q) : ℝ) ≤
      (cubeSize n : ℝ) ^ ((k : ℝ) - 2) *
        ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.Nonempty),
          conditionalSecondMoment f S / (q : ℝ) ^ S.card := by sorry

end CyclicForrelation.Even
