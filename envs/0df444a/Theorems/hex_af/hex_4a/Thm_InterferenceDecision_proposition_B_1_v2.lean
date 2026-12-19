-- Prove2me | Theorems.hex_af.hex_4a.Thm_InterferenceDecision_proposition_B_1_v2
-- name    : InterferenceDecision.proposition_B_1_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:35.487068+00:00
-- url     : https://prove2.me/theorems/af4ab80f-639b-5ec1-87df-dcc5385c47a4
-- title:
--   Proposition B.1 — state laws seen by customers are ordered under a strictly positive treatment (corrected: i ≥ 2, full-support ν₁, mixed Z₁…Z_{N−1}, booking probabilities below 1)
-- statement:
--   Let the platform satisfy the standing assumptions, the treatment be strictly positive with $p_1(k)<1$ for every $k$ (correction), and $\nu_1$ be the state distribution seen by the first customer; $\nu^Z_i$ is the distribution seen by customer $i$ under the assignment $Z$, and $\nu^1_i,\nu^0_i$ those under global treatment and global control.
--   1. If $\nu_1$ has full support (e.g. $\nu_1=\pi_0$), then $\nu^0_i\prec_d\nu^1_i$ for every customer $i\ge2$.
--   2. For every $Z\in\{0,1\}^N$ with $N_0>0$, $N_1>0$ and every customer $i\le N$: (1) $\nu^Z_i=\nu^1_i$, (2) $\nu^Z_i=\nu^0_i$, or (3) $\nu^0_i\prec_d\nu^Z_i\prec_d\nu^1_i$.
--   3. If $\nu_1$ has full support and $Z_1,\dots,Z_{N-1}$ contain both values (in particular if $N_0>1$ and $N_1>1$), there is a customer $i\le N$ such that (3) holds for every customer $j$ with $i\le j\le N$.
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - reading: K homogeneous listings; Assumption 3.1 p(0) > ⋯ > p(K−1) > p(K) = 0 → 1 ≤ K; reason: the chain p(0) > ⋯ > p(K−1) presupposes at least one listing
--   - encoding: p_z(k) a booking probability → p_z(k) ≤ 1 stated in BookingAssumption (nonnegativity follows from Assumption 3.1); reason: p_z(k) is a probability; excludes nothing
--   - reading: Assumption 3.2: 0 < τ(k) ≤ τ(k+1) for k = 1, …, K−1 → τ(0) = 0, τ(k) > 0 for every k ≥ 1, τ nondecreasing on {0,…,K}; reason: τ(0) = 0 is stated on p. 59; τ(K) > 0 for K = 1 because τ(k) is the parameter of an exponential holding time (p. 10)
--   - correction: ν⁰_i ≺_d ν¹_i for every customer i (no condition on ν₁) → for every customer i ≥ 2, when ν₁ has full support; reason: at i = 1, ν⁰_1 = ν¹_1 = ν₁ (the proof's base case, p. 64) and ≺_d is strict; with ν₁ = δ_K no customer books, so ν⁰_2 = ν¹_2 as well. Excluded: i = 1, and ν₁ without full support; Assumption 5.1 (ν₁ = π₀ > 0) has full support
--   - correction: there is a customer i such that (3) holds for all j ≥ i, for every Z with N_0, N_1 > 0 → for every Z whose first N − 1 entries contain both values, when ν₁ has full support; reason: Z = (1,…,1,0): ν^Z_i depends only on Z_1, …, Z_{i−1}, so ν^Z_i = ν¹_i for all i ≤ N and (3) never holds; ν₁ = δ_K, Z = (1,0,·): ν^Z_3 = ν⁰_3. The proof assumes N_0 > 1 and N_1 > 1 (p. 64), which implies the new hypothesis. Excluded: Z whose first N − 1 entries are constant, and ν₁ without full support
--   - encoding: ν^Z_i(k) = liminf_{ε→0} P(X_{A_i−ε} = k | Z) (22) → the recursion ν_1 = ν₁, ν_{i+1} = ν_i^† M (booking step (48), interarrival kernel M of (50)); reason: the paper's characterization of ν^Z_i (p. 62-64)
--   - encoding: customers 1, 2, …, N and laws ν^Z_i → customer index i − 1 (from 0): lawSeen ν₁ ζ (i − 1) is ν^Z_i; Z ∈ {0,1}^N is extended to a sequence by extendAssign; reason: indexing convention; ν^Z_i depends only on Z_1, …, Z_{i−1}
--   - correction: booking probabilities in $[0,1]$ (Assumption 3.1) → $p_1(k)<1$ for every $k$ (hence $p_0(k)\le p_1(k)<1$ for a positive treatment); reason: the proof's strict-monotonicity step needs the customer step $\nu\mapsto\nu^\dagger M$ to be injective, which fails when a booking probability equals $1$. With $K=1$, $\lambda=1$, $\tau=(0,1)$, $p_0=(1/2,0)$, $p_1=(1,0)$, every customer who follows a treated customer sees the law $(1/2,1/2)=\pi_1$ whatever came before, so the strict comparisons fail. Excluded: platforms on which some treated customer books with certainty
--
--   **Formalization Note.** This statement supersedes `InterferenceDecision.proposition_B_1`, which allowed booking probabilities equal to $1$ and was disproved. It has not been proved.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Proposition B.1, p. 61

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Proposition B.1** (arXiv:2410.06580v4, Proposition B.1, p. 61; corrected). Suppose the
treatment is strictly positive (Definition 3.1) and `ν₁` is the state distribution seen by the first
customer. Customers are indexed from `0` (`lawSeen ν₁ ζ i` is the paper's `ν^Z_{i+1}`).
* if `ν₁` has full support (as `ν₁ = π₀` of Assumption 5.1 does), `ν⁰_i ≺_d ν¹_i` for every customer
  `i ≥ 2` (printed: every `i`; at `i = 1`, `ν⁰_1 = ν¹_1 = ν₁`);
* for every `Z` with `N₀ > 0` and `N₁ > 0` and every customer `i ≤ N`: (1) `ν^Z_i = ν¹_i`, (2)
  `ν^Z_i = ν⁰_i`, or (3) `ν⁰_i ≺_d ν^Z_i ≺_d ν¹_i`;
* if `ν₁` has full support and `Z₁, …, Z_{N−1}` contain both values (e.g. `N₀ > 1` and `N₁ > 1`),
  there is a customer `i ≤ N` such that (3) holds for all `j` with `i ≤ j ≤ N` (printed for all `Z`
  with `N₀, N₁ > 0` and no condition on `ν₁`).

Corrected version: the treated booking probabilities are strictly below `1` (`hlt`; with a
positive treatment this gives `p₀(k) ≤ p₁(k) < 1`). If `p₁(0) = 1` the booking step forgets the
state law (`K = 1`, `p₁ = (1, 0)`): every customer after a treated one sees the same law, and the
strict comparisons fail. -/
theorem proposition_B_1_v2 {K : ℕ} (P : Platform K) (hP : P.Valid) (hpos : P.StrictlyPositive)
    (hlt : ∀ k, P.p1 k < 1)
    (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁) :
    ((∀ k, 0 < ν₁ k) → ∀ i : ℕ, 1 ≤ i →
      StochDom (P.lawSeen ν₁ (fun _ => true) i) (P.lawSeen ν₁ (fun _ => false) i)) ∧
    (∀ (N : ℕ) (Z : Fin N → Bool), 0 < nCtrl Z → 0 < nTreat Z → ∀ i : ℕ, i < N →
      P.lawSeen ν₁ (extendAssign Z) i = P.lawSeen ν₁ (fun _ => true) i ∨
      P.lawSeen ν₁ (extendAssign Z) i = P.lawSeen ν₁ (fun _ => false) i ∨
      (StochDom (P.lawSeen ν₁ (extendAssign Z) i) (P.lawSeen ν₁ (fun _ => false) i) ∧
        StochDom (P.lawSeen ν₁ (fun _ => true) i) (P.lawSeen ν₁ (extendAssign Z) i))) ∧
    ((∀ k, 0 < ν₁ k) → ∀ (N : ℕ) (Z : Fin N → Bool),
      (∃ j : Fin N, (j : ℕ) + 1 < N ∧ Z j = true) →
      (∃ j : Fin N, (j : ℕ) + 1 < N ∧ Z j = false) →
      ∃ i : ℕ, i < N ∧ ∀ j : ℕ, i ≤ j → j < N →
        StochDom (P.lawSeen ν₁ (extendAssign Z) j) (P.lawSeen ν₁ (fun _ => false) j) ∧
          StochDom (P.lawSeen ν₁ (fun _ => true) j) (P.lawSeen ν₁ (extendAssign Z) j)) := by sorry

end InterferenceDecision
