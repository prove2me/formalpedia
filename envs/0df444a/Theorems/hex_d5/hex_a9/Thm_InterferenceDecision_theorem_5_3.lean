-- Prove2me | Theorems.hex_d5.hex_a9.Thm_InterferenceDecision_theorem_5_3
-- name    : InterferenceDecision.theorem_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:26.273111+00:00
-- url     : https://prove2.me/theorems/d5a97349-86ea-5145-a09c-d0a34f60d1dc
-- title:
--   Theorem 5.3 — for the mean-field scaled family, σ²_UB(K) ≥ Cγ^K with C > 0, γ > 1 (corrected: τ̄(0) = 0, p̄₀(1) = p̄₁(1) = 0; ρ, π sum from k = 0)
-- statement:
--   Fix $\bar\lambda>0$ and functions $\bar p_0,\bar p_1,\bar\tau$ continuous on $[0,1]$ with $0<\bar p_0(s)<\bar p_1(s)<1$ for $s\in[0,1)$, $\bar p_0,\bar p_1$ strictly decreasing on $[0,1]$, $\bar\tau(s)>0$ for $s\in(0,1]$, $\bar\tau$ nondecreasing on $[0,1]$, $\bar p_0(1)=\bar p_1(1)=0$ and $\bar\tau(0)=0$; fix $0<a<1$. For each $K\ge1$ let $\lambda^{(K)}=K\bar\lambda$, $\tau^{(K)}(x)=K\bar\tau(x/K)$, $p_z^{(K)}(x)=\bar p_z(x/K)$ ($x=0,\dots,K$). Then every $K$-th system satisfies the standing assumptions and has a strictly positive treatment, and there are constants $C>0$ and $\gamma>1$ such that $\sigma^2_{UB}(K)\ge C\gamma^K$ for all $K\ge1$, where $\sigma^2_{UB}(K)$ is the Cramér-Rao quantity (38) of the $K$-th system.
--
--   Differences from the source:
--   - encoding: customer types γ with rates λ_γ and booking probabilities p_{γ,z}(k) → the aggregate rate λ and p_z(k) = λ⁻¹ Σ_γ λ_γ p_{γ,z}(k) are the data of the platform; Assumption 3.1 is imposed on p_0, p_1; reason: only λ and p_z enter the model (p. 10-11); every typed model gives such p_z satisfying Assumption 3.1, and any p_z is the one-type model
--   - correction: ρ = Σ_{k=1}^{K} π(k)p(k) (2) and the normalization Σ_{k=1}^{K} π(k) = 1 (p. 10-11) → sums over the state space k = 0, …, K; reason: typo: the state space is {0,…,K}; ρ_z = Σ_k π_z(k)p_z(k) on p. 12 and Σ_{k=0}^{K−1} λp_1(k)π_1(k) in the proof of Proposition 3.1 (p. 59) include k = 0
--   - encoding: π the unique distribution with πQ = 0 (p. 10) → ctmcStationary: the unique solution of πQ = 0, Σ_k π(k) = 1 (value 0 if not unique); reason: the solution is unique under the standing assumptions (irreducible finite birth-death chain), so the default value is never reached
--   - correction: p̄z(1) = 0 and τ̄z(0) = 0 → p̄_0(1) = p̄_1(1) = 0 and τ̄(0) = 0; reason: typo: there is a single τ̄ (introduced without subscript in the same sentence), and τ^{(K)}(0) = Kτ̄(0) must be the zero departure rate of state 0; p̄z(1) = 0 is meant for z = 0, 1
--   - reading: constants C, γ "which depend on the system parameters λ̄, p̄0, p̄1, and τ̄" → C and γ are chosen after λ̄, p̄_0, p̄_1, τ̄ and a, before K; reason: the theorem fixes the experiment's a, and the proof's constants (s*_a, c_7, c_8) depend on it
--   - encoding: functions [0,1] → ℝ; "for all s < 1"; "τ̄(s) > 0 for all s > 0" → functions ℝ → ℝ with every condition imposed on [0,1]: s ∈ [0,1), s ∈ (0,1]; reason: only values on [0,1] enter the K-th systems
--   - reading: σ²_UB(K), "the Cramér-Rao lower bound for the K'th system" → the explicit quantity (38) of Appendix A.4 for the K-th system, with v the fundamental-matrix value function; reason: σ²_UB is defined by (38) (p. 52, 54); the inequality NVar(θ̂_N) ≥ σ²_UB (Theorem A.4, quoted from [14]) is not part of this theorem
--   - encoding: 0/0 in (38) where φ_a(x) = 0 → the summand is 0; reason: φ_a(x) = 0 forces φ_z(x) = 0 ((K,1), or (0,0) when p_0(0) = p_1(0) = 1); the paper's sum has no such terms
--   - encoding: the unreachable arrival state (K,1) → its row is that of (K,0); reason: it has probability 0 and does not affect φ, v on reachable states or (38)
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Theorem 5.3, p. 28

import Mathlib
import Definitions.hex_49.hex_a3.Def_InterferenceDecision_CramerRao

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace InterferenceDecision

/-- **Theorem 5.3** (arXiv:2410.06580v4, Theorem 5.3, p. 28). Fix `λ̄ > 0` and functions
`p̄₀, p̄₁, τ̄ : [0, 1] → ℝ`, continuous on `[0, 1]`, with `0 < p̄₀(s) < p̄₁(s) < 1` for all `s < 1`,
`p̄₀, p̄₁` strictly decreasing, `τ̄(s) > 0` for all `s > 0`, `τ̄` nondecreasing, `p̄₀(1) = p̄₁(1) = 0` and
`τ̄(0) = 0`. For each `K` let `λ^{(K)} = Kλ̄`, `τ^{(K)}(x) = Kτ̄(x/K)`, `p_z^{(K)}(x) = p̄_z(x/K)`. Then
each `K`-th system is a platform with strictly positive treatment, and for `0 < a < 1` there are
constants `C > 0` and `γ > 1` with `σ²_UB(K) ≥ C γ^K` for all `K ≥ 1`. -/
theorem theorem_5_3 (lb : ℝ) (pb0 pb1 tb : ℝ → ℝ) (hlb : 0 < lb)
    (hc0 : ContinuousOn pb0 (Set.Icc 0 1)) (hc1 : ContinuousOn pb1 (Set.Icc 0 1))
    (hct : ContinuousOn tb (Set.Icc 0 1))
    (hp : ∀ s ∈ Set.Ico (0 : ℝ) 1, 0 < pb0 s ∧ pb0 s < pb1 s ∧ pb1 s < 1)
    (hd0 : StrictAntiOn pb0 (Set.Icc 0 1)) (hd1 : StrictAntiOn pb1 (Set.Icc 0 1))
    (ht : ∀ s ∈ Set.Ioc (0 : ℝ) 1, 0 < tb s) (htm : MonotoneOn tb (Set.Icc 0 1))
    (h10 : pb0 1 = 0) (h11 : pb1 1 = 0) (ht0 : tb 0 = 0)
    (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1) :
    (∀ K : ℕ, 1 ≤ K →
      (scaledPlatform K lb pb0 pb1 tb).Valid ∧ (scaledPlatform K lb pb0 pb1 tb).StrictlyPositive) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ γ : ℝ, 1 < γ ∧ ∀ K : ℕ, 1 ≤ K →
      C * γ ^ K ≤ (scaledPlatform K lb pb0 pb1 tb).sigmaUB a := by sorry

end InterferenceDecision
