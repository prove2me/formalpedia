-- Prove2me | Theorems.hex_6c.hex_02.Thm_TargetingNoTransfers_proposition_9
-- name    : TargetingNoTransfers.proposition_9
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:51:38.870995+00:00
-- url     : https://prove2.me/theorems/6c0224f3-8ea1-51f2-ad7f-c167067e62a9
-- title:
--   Proposition 9 — the stationary waitlist problem reduces to the baseline problem with Σ_i y_i ≤ 1/(1−δ)
-- statement:
--   In the waitlist model (Section 3 assumptions on $V,F,s$ and $\delta\in[0,1)$):
--   1. for every feasible stationary allocation rule $z$, the reduced form $y_i(v)=E_{a\sim z(v)}[\sum_t\delta^t\mathbf 1\{a_t=i\}]$ (24) is feasible in the baseline model and has the same welfare: $\int_VE_{a\sim z(v)}[\sum_t\delta^tv_{a_t}]\,dF(v)=\int_Vv\cdot y(v)\,dF(v)$ (25);
--   2. for every (measurable) $y$ feasible in the baseline model with $\sum_iy_i(v)\le1/(1-\delta)$ for every $v\in V$ (26), the stationary rule that permanently assigns a type $v$ to good $i$ with probability $(1-\delta)y_i(v)$ and to no good with the remaining probability is feasible in the dynamic problem, its reduced form is $y$, and (25) holds.
--
--   Differences from the source:
--   - generalization: Assumption 1 on G (imposed throughout from p. 10) → not assumed: G is the law of Θ, with no density hypothesis; reason: neither the statement nor the proof uses a density; the statement under Assumption 1 is the special case
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: stationary allocation rules z : V → Δ(A^{N₀}), A = {∅, 1, …, N} → Markov-kernel-valued maps ProbabilityTheory.Kernel (R^N) (ℕ → Fin (N+1)) with z(v) a probability measure for v ∈ V; 0 ∈ Fin (N+1) is ∅; reason: measurability in v is needed for the integrals in (O''), (S''); values off V play no role
--   - encoding: the stationary rule that permanently assigns v to good i with probability (1 − δ)y_i(v), and to no good otherwise → ∃ a kernel z equal on V to permanentAssign δ y (the mixture of constant paths), with the stated properties; reason: the rule is determined on V, the only place it is used; the kernel's existence (measurability) is part of the claim
--   - reading: in the converse, a feasible allocation rule y of the baseline model (its measurability implicit in the integrals of (S), (O)) → y measurable (Borel), hypothesis `Measurable y`; reason: the paper's integrals presuppose measurable rules; FeasibleOrig alone only makes y F-a.e. measurable, and an IC rule breaking ties on an F-null non-Borel set admits no measurable stationary rule equal to the permanent-assignment rule on all of V, so without it the Lean claim fails for a reason the paper does not consider
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Proposition 9, p. 42

import Mathlib
import Definitions.hex_65.hex_e4.Def_TargetingNoTransfers_Waitlist

open MeasureTheory

namespace TargetingNoTransfers

/-- **Proposition 9** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Proposition 9, p. 42). For any feasible stationary allocation rule
`z : V → Δ(A^{ℕ₀})`, the reduced form `y_i(v) = E_{a∼z(v)}[∑_t δ^t 1{a_t = i}]` (24) is feasible
in the baseline model and has the same welfare (25). Conversely, for any feasible `y` in the
baseline model with `∑_i y_i(v) ≤ 1/(1 − δ)` for every `v` (26), the stationary rule that
permanently assigns a type `v` to good `i` with probability `(1 − δ) y_i(v)` and to no good with
the remaining probability is feasible in the dynamic problem; its reduced form is `y` and (25)
holds.

**Formalization Note.**
* The waitlist model has the Section 3 assumptions on `V`, `F`, `s` and `δ ∈ [0, 1)`.
* A stationary rule is a kernel from `ℝ^N` to paths; only its values on `V` matter. In the
  converse, the stated rule is any kernel equal on `V` to `permanentAssign δ y`, and its
  existence is part of the conclusion.
* In the converse `y` is a measurable (Borel) allocation rule, as the paper's integrals in (S)
  and (O) presuppose. `FeasibleOrig` alone only makes `y` `F`-a.e. measurable, and an IC rule
  that breaks ties on an `F`-null set in a non-Borel way has no measurable stationary rule equal
  to `permanentAssign δ y` on all of `V`.
-/
theorem proposition_9 {N : ℕ} (V : Set (Pt N)) (F : Measure (Pt N)) (s : Pt N) (δ : ℝ)
    (hN : 2 ≤ N) (hF : IsValueModel V F) (hs : ∀ i, 0 < s i) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    (∀ z : ProbabilityTheory.Kernel (Pt N) (ℕ → Fin (N + 1)), FeasibleWait V F s δ z →
      FeasibleOrig V F s (reducedForm δ z) ∧ welfareWait F δ z = welfareOrig F (reducedForm δ z)) ∧
    (∀ y : Pt N → Pt N, Measurable y → FeasibleOrig V F s y → (∀ v ∈ V, ∑ i, y v i ≤ 1 / (1 - δ)) →
      ∃ z : ProbabilityTheory.Kernel (Pt N) (ℕ → Fin (N + 1)),
        (∀ v ∈ V, z v = permanentAssign δ y v) ∧ FeasibleWait V F s δ z ∧
        (∀ v ∈ V, reducedForm δ z v = y v) ∧ welfareWait F δ z = welfareOrig F y) := by sorry

end TargetingNoTransfers
