-- Prove2me | Theorems.hex_c9.hex_98.Thm_OLOBidRobust_lemma_2
-- name    : OLOBidRobust.lemma_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:39.179786+00:00
-- url     : https://prove2.me/theorems/c998f579-a5db-508b-8ce6-b76fbe2ad6e5
-- title:
--   Lemma 2 — new concave formulation over Q = Δ_{K+1}: concavity, the printed gradient (norm ≤ 1, supergradient, derivative), q_s and s_q
-- statement:
--   Lemma 2 (New Concave Formulation). Let $K\ge1$, $0<\varepsilon\le1/K$, $b_i=i\varepsilon$, $F$ the CDF of a distribution on $[0,1]$, $d\in\Delta_{K+1}$ and $Q=\Delta_{K+1}$.
--   1. $q\in Q\mapsto u(q\mid F,d)$ of (5) is concave.
--   2. For $h=b_i$ the vector $\nabla_q u(q\mid F,h)$ with $[\nabla_q u]_j=0$ for $j\le i$ and $F^-(\sum_{\ell=1}^i q_\ell)-b_{j-1}$ for $j\ge i+1$ satisfies, for $q\in Q$: $\|\nabla_q u(q\mid F,h)\|_\infty\le1$; $u(q'\mid F,h)\le u(q\mid F,h)+\langle\nabla_q u(q\mid F,h),q'-q\rangle$ for all $q'\in Q$; and, if $i=0$ or $F^-$ is continuous at $\sum_{\ell\le i}q_\ell$, its $j$-th coordinate is the partial derivative in $x_j$ at $x=q$ of $x\in\mathbb R^{K+1}\mapsto u(M_{Q\to P}(x)\mid F,h)$ (formula (3)).
--   3. For a non-decreasing left-continuous $s$ with $q_{s,j}=\mathbb P_{v\sim F}(s(v)=b_{j-1})$: $q_s\in Q$, $u(s\mid F,d)=u(q_s\mid F,d)$ (5) and $\mathrm{Rev}(s\mid F,d)=\mathrm{Rev}(q_s\mid d)$ (6).
--   4. If $F$ is absolutely continuous and $q\in Q$, then $u(s_q\mid F,d)=u(q\mid F,d)$.
--
--   Differences from the source:
--   - reading: item 2: 'The gradient ∇_q u(q | F, h) for h = b_i is [formula]' → gradQ is defined by the printed formula and item 2 asserts (a) |gradQ_j| ≤ 1, (b) the supergradient inequality on Q, (c) HasDerivAt of r ↦ uPb F ε (MQP (update q j r)) i at q_j with value gradQ_j whenever i = 0 or genInv F is continuous at ∑_{ℓ≤i} q_ℓ; reason: F⁻ may jump, so the printed vector is a (partial) derivative only where F⁻ is continuous; it is a supergradient everywhere, which is what Theorem 4, Corollary 1 and Theorem 5 use; it is the pullback of ∇_p u through M_{Q→P} (Appendix D)
--   - encoding: a value distribution with CDF F : [0,1] → [0,1] → a probability measure μ on ℝ with μ([0,1]) = 1 and F = ProbabilityTheory.cdf μ; expectations E_{v∼F} are Bochner integrals against μ; reason: every distribution on [0,1] is such a measure and its CDF determines it
--   - encoding: a bidding strategy s : [0,1] → {b_0, …, b_K}, non-decreasing and left-continuous → s : ℝ → Fin (K+1) (the bid index) with IsMonoLC: measurable on ℝ, MonotoneOn on [0,1], v ↦ b_{s v} left-continuous at every v ∈ (0,1]; reason: values outside [0,1] are irrelevant (the value distribution lives on [0,1]); measurability only fixes them, and b_i = iε is strictly increasing so the index order is the bid order
--   - encoding: s_q: b_0 on [0, F⁻(q_1)], b_i on (F⁻(∑_{ℓ≤i} q_ℓ), F⁻(∑_{ℓ≤i+1} q_ℓ)] for i ∈ [K] → sQ F q v = the largest i with F⁻(∑_{ℓ≤i} q_ℓ) < v (0 if none), which also bids b_K on (F⁻(∑_{ℓ≤K} q_ℓ), 1]; reason: the printed intervals stop at F⁻(1), which may be < 1, so s_q must be extended; the extension is Algorithm 2's convention (p. 14) and changes s_q only on an F-null set
--   - encoding: Q = Δ_{K+1} with coordinates q_1, …, q_{K+1}, q_j the probability of bid b_{j−1}; d ∈ Δ_{K+1} indexed 0..K → q : Fin (K+1) → ℝ in stdSimplex, Lean coordinate m is the source's q_{m+1} (the probability of b_m); d : Fin (K+1) → ℝ in stdSimplex; reason: Lean convention; same objects
--   - encoding: ∇_q u(q | F, b_i) as printed in Lemma 2 item 2 (0 for j ≤ i, F⁻(∑_{ℓ≤i} q_ℓ) − b_{j−1} for j ≥ i+1) → gradQ F ε q i, defined by that formula (Lean coordinate m: 0 if m < i, else genInv F (psum q i) − b_m); reason: the printed vector is the pullback of ∇_p u through M_{Q→P} and is used as such in Algorithms 1-2 and Appendix D; it is not the Euclidean gradient of (5), so it is defined by its formula
-- source:
--   Yang Cai, Haipeng Luo, Chen-Yu Wei and Weiqiang Zheng, Is Online Linear Optimization Sufficient for Strategic Robustness?, arXiv:2602.12253v2, Lemma 2, p. 11 (PDF 13)

import Mathlib
import Definitions.hex_d0.hex_dc.Def_OLOBidRobust_Model

set_option autoImplicit false

open MeasureTheory Set ProbabilityTheory

namespace OLOBidRobust

/-- Lemma 2 (New Concave Formulation), arXiv:2602.12253v2, p. 11 (PDF 13). Bids `b_i = i ε` with
`K ≥ 1`, `0 < ε ≤ 1/K`; `μ` is a value distribution on `[0, 1]` with CDF `F = cdf μ`;
`d ∈ Δ_{K+1}`; `Q = Δ_{K+1}`.
1. `q ↦ u(q | F, d)` (5) is concave on `Q`.
2. For `h = b_i`, the printed vector `g = ∇_q u(q | F, h)` (`gradQ`) satisfies, for `q ∈ Q`:
   `‖g‖_∞ ≤ 1`; `u(q' | F, h) ≤ u(q | F, h) + ⟨g, q' − q⟩` for every `q' ∈ Q` (a supergradient);
   and, when `i = 0` or `F⁻` is continuous at `∑_{ℓ≤i} q_ℓ`, `g_j` is the partial derivative in `x_j` at
   `x = q` of `x ↦ u(M_{Q→P}(x) | F, h)` (formula (3) composed with `M_{Q→P}` on `ℝ^{K+1}`).
3. For a non-decreasing left-continuous strategy `s`: `q_s ∈ Q`, `u(s | F, d) = u(q_s | F, d)` (5)
   and `Rev(s | F, d) = Rev(q_s | d)` (6).
4. If `F` is absolutely continuous and `q ∈ Q`, then `u(s_q | F, d) = u(q | F, d)`. -/
theorem lemma_2 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hεK : ε ≤ 1 / K)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc 0 1) = 1)
    (d : Fin (K + 1) → ℝ) (hd : d ∈ stdSimplex ℝ (Fin (K + 1))) :
    -- item 1
    ConcaveOn ℝ (QSet K) (fun q => uQ (cdf μ) ε q d) ∧
    -- item 2
    (∀ i : Fin (K + 1), ∀ q ∈ QSet K,
      (∀ j, |gradQ (cdf μ) ε q i j| ≤ 1) ∧
      (∀ q' ∈ QSet K, uQb (cdf μ) ε q' i ≤
          uQb (cdf μ) ε q i + ∑ j, gradQ (cdf μ) ε q i j * (q' j - q j)) ∧
      (i.val = 0 ∨ ContinuousAt (genInv (cdf μ)) (psum q i.val) →
        ∀ j, HasDerivAt (fun r : ℝ => uPb (cdf μ) ε (MQP (Function.update q j r)) i)
          (gradQ (cdf μ) ε q i j) (q j))) ∧
    -- item 3
    (∀ s : Strategy K, IsMonoLC ε s →
      qS μ s ∈ QSet K ∧ uS μ ε s d = uQ (cdf μ) ε (qS μ s) d ∧ RevS μ ε s d = RevQ ε (qS μ s) d) ∧
    -- item 4
    (μ ≪ volume → ∀ q ∈ QSet K, uS μ ε (sQ (cdf μ) q) d = uQ (cdf μ) ε q d) := by sorry

end OLOBidRobust
