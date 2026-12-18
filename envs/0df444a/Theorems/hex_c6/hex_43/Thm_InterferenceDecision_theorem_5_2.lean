-- Prove2me | Theorems.hex_c6.hex_43.Thm_InterferenceDecision_theorem_5_2
-- name    : InterferenceDecision.theorem_5_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:26.483565+00:00
-- url     : https://prove2.me/theorems/c6432e63-ffe4-5abe-baa1-acfa56680c31
-- title:
--   Theorem 5.2 — asymptotic bias: strictly positive ⇒ ADE_a > GTE > 0, strictly negative ⇒ ADE_a < GTE < 0, so |ADE_a| > |GTE| > 0 (corrected: ρ and π sum over k = 0, …, K)
-- statement:
--   For the platform under the standing assumptions and any treatment allocation $a\in[0,1]$: if the treatment is strictly positive, then $ADE_a>GTE>0$; if it is strictly negative, then $ADE_a<GTE<0$; hence for every strictly sign-consistent treatment $|ADE_a|>|GTE|>0$.
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - reading: K homogeneous listings; Assumption 3.1 p(0) > ⋯ > p(K−1) > p(K) = 0 → 1 ≤ K; reason: the chain p(0) > ⋯ > p(K−1) presupposes at least one listing
--   - encoding: p_z(k) a booking probability → p_z(k) ≤ 1 stated in BookingAssumption (nonnegativity follows from Assumption 3.1); reason: p_z(k) is a probability; excludes nothing
--   - reading: Assumption 3.2: 0 < τ(k) ≤ τ(k+1) for k = 1, …, K−1 → τ(0) = 0, τ(k) > 0 for every k ≥ 1, τ nondecreasing on {0,…,K}; reason: τ(0) = 0 is stated on p. 59; τ(K) > 0 for K = 1 because τ(k) is the parameter of an exponential holding time (p. 10)
--   - encoding: π the unique distribution with πQ = 0 (p. 10) → ctmcStationary: the unique solution of πQ = 0, Σ_k π(k) = 1 (value 0 if not unique); reason: the solution is unique under the standing assumptions (irreducible finite birth-death chain), so the default value is never reached
--   - correction: ρ = Σ_{k=1}^{K} π(k)p(k) (2) and the normalization Σ_{k=1}^{K} π(k) = 1 (p. 10-11) → sums over the state space k = 0, …, K; reason: typo: the state space is {0,…,K}; ρ_z = Σ_k π_z(k)p_z(k) on p. 12 and Σ_{k=0}^{K−1} λp_1(k)π_1(k) in the proof of Proposition 3.1 (p. 59) include k = 0
--   - reading: a not restricted in the statement → a ∈ [0,1]; reason: Section 3.2 declares a ∈ [0,1] and Section 3.3 fixes a; at a = 1, ADE_1 − GTE = Σ_k (π_0(k) − π_1(k))p_0(k) > 0 since π_1 ≻_d π_0 and p_0 is strictly decreasing (a = 0 is symmetric), so the endpoints hold
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem 5.2, p. 26

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem 5.2** (arXiv:2410.06580v4, Theorem 5.2, p. 26). If the treatment is strictly positive
(Definition 3.1), then `ADE_a > GTE > 0`. If the treatment is strictly negative, then
`ADE_a < GTE < 0`. Thus for any strictly sign-consistent intervention, `|ADE_a| > |GTE| > 0`. Here
`a ∈ [0, 1]` is the treatment allocation of Section 3.2. -/
theorem theorem_5_2 {K : ℕ} (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (P.StrictlyPositive → P.GTE < P.ADE a ∧ 0 < P.GTE) ∧
    (P.StrictlyNegative → P.ADE a < P.GTE ∧ P.GTE < 0) ∧
    (P.StrictlySignConsistent → |P.GTE| < |P.ADE a| ∧ 0 < |P.GTE|) := by sorry

end InterferenceDecision
