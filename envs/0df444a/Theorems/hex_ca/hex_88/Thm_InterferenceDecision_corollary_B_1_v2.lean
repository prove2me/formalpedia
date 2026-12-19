-- Prove2me | Theorems.hex_ca.hex_88.Thm_InterferenceDecision_corollary_B_1_v2
-- name    : InterferenceDecision.corollary_B_1_v2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-18T19:14:01.49052+00:00
-- url     : https://prove2.me/theorems/ca883f64-669c-552e-9aa9-b369eef54e7e
-- title:
--   Corollary B.1 — started at π₀ (π₁), global control (treatment) stays there; the other system lies strictly between π₀ and π₁ from customer 2 on (corrected: sums over k = 0…K; booking probabilities <1)
-- statement:
--   Suppose the platform satisfies the standing assumptions and the treatment is strictly positive with $p_1(k)<1$ for every $k$ (correction). If $\nu_1=\pi_0$, then $\nu^0_i=\pi_0$ for every customer $i$, and $\pi_0\prec_d\nu^1_i\prec_d\pi_1$ for every $i>1$. Similarly, if $\nu_1=\pi_1$, then $\nu^1_i=\pi_1$ for every $i$, and $\pi_0\prec_d\nu^0_i\prec_d\pi_1$ for every $i>1$.
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - reading: K homogeneous listings; Assumption 3.1 p(0) > ⋯ > p(K−1) > p(K) = 0 → 1 ≤ K; reason: the chain p(0) > ⋯ > p(K−1) presupposes at least one listing
--   - encoding: p_z(k) a booking probability → p_z(k) ≤ 1 stated in BookingAssumption (nonnegativity follows from Assumption 3.1); reason: p_z(k) is a probability; excludes nothing
--   - reading: Assumption 3.2: 0 < τ(k) ≤ τ(k+1) for k = 1, …, K−1 → τ(0) = 0, τ(k) > 0 for every k ≥ 1, τ nondecreasing on {0,…,K}; reason: τ(0) = 0 is stated on p. 59; τ(K) > 0 for K = 1 because τ(k) is the parameter of an exponential holding time (p. 10)
--   - encoding: π the unique distribution with πQ = 0 (p. 10) → ctmcStationary: the unique solution of πQ = 0, Σ_k π(k) = 1 (value 0 if not unique); reason: the solution is unique under the standing assumptions (irreducible finite birth-death chain), so the default value is never reached
--   - correction: ρ = Σ_{k=1}^{K} π(k)p(k) (2) and the normalization Σ_{k=1}^{K} π(k) = 1 (p. 10-11) → sums over the state space k = 0, …, K; reason: typo: the state space is {0,…,K}; ρ_z = Σ_k π_z(k)p_z(k) on p. 12 and Σ_{k=0}^{K−1} λp_1(k)π_1(k) in the proof of Proposition 3.1 (p. 59) include k = 0
--   - encoding: ν^Z_i(k) = liminf_{ε→0} P(X_{A_i−ε} = k | Z) (22) → the recursion ν_1 = ν₁, ν_{i+1} = ν_i^† M (booking step (48), interarrival kernel M of (50)); reason: the paper's characterization of ν^Z_i (p. 62-64)
--   - encoding: customers 1, 2, …, N and laws ν^Z_i → customer index i − 1 (from 0): lawSeen ν₁ ζ (i − 1) is ν^Z_i; Z ∈ {0,1}^N is extended to a sequence by extendAssign; reason: indexing convention; ν^Z_i depends only on Z_1, …, Z_{i−1}
--   - correction: booking probabilities in $[0,1]$ (Assumption 3.1) → $p_1(k)<1$ for every $k$ (hence $p_0(k)\le p_1(k)<1$ for a positive treatment); reason: the proof's strict-monotonicity step needs the customer step $\nu\mapsto\nu^\dagger M$ to be injective, which fails when a booking probability equals $1$. With $K=1$, $\lambda=1$, $\tau=(0,1)$, $p_0=(1/2,0)$, $p_1=(1,0)$, every customer who follows a treated customer sees the law $(1/2,1/2)=\pi_1$ whatever came before, so the strict comparisons fail. Excluded: platforms on which some treated customer books with certainty
--
--   **Formalization Note.** This statement supersedes `InterferenceDecision.corollary_B_1`, which allowed booking probabilities equal to $1$ and was disproved. It has not been proved.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Corollary B.1, p. 62

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Corollary B.1** (arXiv:2410.06580v4, Corollary B.1, p. 62). Suppose the treatment is strictly
positive (Definition 3.1). If `ν₁ = π₀`, then `ν⁰_i = π₀` for all `i`; further, for all `i > 1`,
`π₀ ≺_d ν¹_i ≺_d π₁`. Similarly, if `ν₁ = π₁`, then `ν¹_i = π₁` for all `i`; further, for all
`i > 1`, `π₀ ≺_d ν⁰_i ≺_d π₁`. Customers are indexed from `0` (`lawSeen ν₁ ζ i` is the paper's
`ν^Z_{i+1}`, so the paper's `i > 1` is `i ≥ 1` here).

Corrected version: the treated booking probabilities are strictly below `1` (`hlt`; with a
positive treatment this gives `p₀(k) ≤ p₁(k) < 1`). If `p₁(0) = 1` the booking step forgets the
state law (`K = 1`, `p₁ = (1, 0)`): every customer after a treated one sees the same law, and the
strict comparisons fail. -/
theorem corollary_B_1_v2 {K : ℕ} (P : Platform K) (hP : P.Valid) (hpos : P.StrictlyPositive)
    (hlt : ∀ k, P.p1 k < 1) :
    ((∀ i : ℕ, P.lawSeen (P.piZ false) (fun _ => false) i = P.piZ false) ∧
      ∀ i : ℕ, 1 ≤ i →
        StochDom (P.lawSeen (P.piZ false) (fun _ => true) i) (P.piZ false) ∧
          StochDom (P.piZ true) (P.lawSeen (P.piZ false) (fun _ => true) i)) ∧
    ((∀ i : ℕ, P.lawSeen (P.piZ true) (fun _ => true) i = P.piZ true) ∧
      ∀ i : ℕ, 1 ≤ i →
        StochDom (P.lawSeen (P.piZ true) (fun _ => false) i) (P.piZ false) ∧
          StochDom (P.piZ true) (P.lawSeen (P.piZ true) (fun _ => false) i)) := by sorry

end InterferenceDecision
