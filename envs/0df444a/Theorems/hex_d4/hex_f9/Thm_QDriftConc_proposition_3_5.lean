-- Prove2me | Theorems.hex_d4.hex_f9.Thm_QDriftConc_proposition_3_5
-- name    : QDriftConc.proposition_3_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:13.851088+00:00
-- url     : https://prove2.me/theorems/d4f98c66-da2d-5dde-a44a-388bfb8059bc
-- title:
--   Proposition 3.5 (corrected: the tail bound needs $\epsilon^2N\ge32et^2\lambda^2$) — qDRIFT on a fixed state
-- statement:
--   Let $H=\sum_{j=1}^Lh_j$ with Hermitian terms on $\mathbb C^d$, $\lambda>0$, $t>0$, and $N\ge(t\lambda)^2$. Let $V=V_N\cdots V_1$ be the i.i.d. qDRIFT product, $U=e^{-itH}$, and $\rho$ any state. Then
--   1. $\mathbb E\big[\tfrac12\|U\rho U^\dagger-V\rho V^\dagger\|_1\big]\le4\sqrt{t^2\lambda^2/N}$;
--   2. for every $\epsilon>0$ with $\epsilon^2N\ge32e\,t^2\lambda^2$: $\Pr\big[\tfrac12\|U\rho U^\dagger-V\rho V^\dagger\|_1>\epsilon\big]\le\exp\big(-\frac{\epsilon^2N}{32e\,t^2\lambda^2}\big)$.
--
--   Differences from the source:
--   - correction: the tail bound for every ϵ > 0 → for ϵ > 0 with ϵ²N ≥ 32e t²λ²; reason: the proof (p. 22) takes q = ϵ²N/(16e t²λ²) in a moment bound valid only for q ≥ 2; counterexample to the printed form: H = X + Z (λ = 2), t = 1/2, N = 1 = (tλ)², ρ = |0⟩⟨0|: both qDRIFT outputs are at half-trace distance 0.550 and 0.459, so for ϵ = 0.1 the probability is 1 > exp(−0.01/(32e)) ≈ 0.99989; excluded cases: ϵ < √(32e t²λ²/N)
--   - encoding: max over states ρ → every density matrix ρ; reason: equivalent
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Proposition 3.5 (p. 21)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Proposition 3.5** (qDRIFT: action on a fixed state, p. 21; corrected: the tail bound
needs `ϵ²N ≥ 32e t²λ²`). For `t > 0`, `λ > 0`, `N ≥ (tλ)²` and every state `ρ`, with
`𝒰(ρ) = UρU†`, `U = exp(−itH)`, and `V = V_N ⋯ V_1` the qDRIFT product:
(i) `E[½‖𝒰(ρ) − VρV†‖₁] ≤ 4 √(t²λ²/N)`;
(ii) `Pr[½‖𝒰(ρ) − VρV†‖₁ > ϵ] ≤ exp(−ϵ²N/(32e t²λ²))` for every `ϵ > 0` with
`ϵ²N ≥ 32e t²λ²`. -/
theorem proposition_3_5 {d L : ℕ} (h : Fin L → Op d) (hH : ∀ j, (h j).IsHermitian)
    (hlam : 0 < lam h) (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : (t * lam h) ^ 2 ≤ N)
    (ρ : Op d) (hρ : IsDensity ρ) :
    qdriftExp h N (fun ω => QAlgorithms.traceNorm
        (hamEvol (hamiltonian h) t * ρ * (hamEvol (hamiltonian h) t)ᴴ -
          qdriftProduct h t N ω * ρ * (qdriftProduct h t N ω)ᴴ) / 2) ≤
      4 * Real.sqrt (t ^ 2 * lam h ^ 2 / N) ∧
    ∀ ε : ℝ, 0 < ε → 32 * Real.exp 1 * t ^ 2 * lam h ^ 2 ≤ ε ^ 2 * N →
      qdriftProb h N {ω | ε < QAlgorithms.traceNorm
          (hamEvol (hamiltonian h) t * ρ * (hamEvol (hamiltonian h) t)ᴴ -
            qdriftProduct h t N ω * ρ * (qdriftProduct h t N ω)ᴴ) / 2} ≤
        Real.exp (-(ε ^ 2 * N) / (32 * Real.exp 1 * t ^ 2 * lam h ^ 2)) := by sorry

end QDriftConc
