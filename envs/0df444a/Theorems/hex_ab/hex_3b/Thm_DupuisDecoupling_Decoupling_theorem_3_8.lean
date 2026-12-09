-- Prove2me | Theorems.hex_ab.hex_3b.Thm_DupuisDecoupling_Decoupling_theorem_3_8
-- name    : DupuisDecoupling.Decoupling.theorem_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:12.291657+00:00
-- url     : https://prove2.me/theorems/ab3bfba5-7f06-574b-a2d2-b58f255129c0
-- title:
--   Theorem 3.8 — smoothed decoupling theorem with $+8\varepsilon$ (corrected: $\mathrm{Tr}\,\omega^{A'E}\le1$)
-- statement:
--   Let $\rho^{AR}$ be a density operator, $\mathcal T^{A\to E}$ a completely positive superoperator such that $\omega^{A'E}=(\mathcal T\otimes\mathcal I^{A'})(\Phi^{AA'})$ has trace at most one, and $\varepsilon>0$. Then
--   $$\int_{\mathbb U(A)}\big\|\mathcal T(U\cdot\rho^{AR})-\omega^E\otimes\rho^R\big\|_1\,dU\le2^{-\frac12H_2^\varepsilon(A'|E)_\omega-\frac12H_2^\varepsilon(A|R)_\rho}+8\varepsilon,$$
--   with the normalized Haar measure on $\mathbb U(A)$.
--
--   Differences from the source:
--   - correction: any completely positive T^{A→E} → T with Tr ω^{A′E} = Tr T(π^A) ≤ 1; reason: H^ε_2 is defined for quantum states only (Definition 2.14, B(ρ, ε) for ρ ∈ D, p. 19), and the proof's 2ε + 6ε accounting bounds Tr ω·‖ρ̂ − ρ‖₁ and ‖ω̂ − ω‖₁ by 2ε, which needs Tr ω ≤ 1 (on Tr ω < 1 the printed ball formula is applied to the subnormalized ω, as the thesis applies H₂ to subnormalized operators throughout; ‖ω̂ − ω‖₁ ≤ 2ε still holds since the purified distance is at most d_F). Counterexample for Tr ω > 1: T = c·id on a qubit, R trivial, ρ = |0⟩⟨0|, ε = 1/100, c = 10: LHS = 2c(1 − 1/2) = 10, while ω̂ = (1 − ε²)Φ/c lies in B(ω, ε) with H₂(A′|E)_ω̂ = −1 + 2 log(c/(1 − ε²)), so RHS ≤ √2(1 − ε²)/c + 8ε < 0.3; see DISPROOF.md
--   - reading: max over B(ρ, ε) (Definition 2.14) → EReal supremum over B(ρ, ε); reason: the thesis asserts the maximum exists; the supremum is its value
--   - encoding: finite-dimensional Hilbert spaces A, R, E and operators on A ⊗ R → ℂ^A for finite types, matrices indexed by A × R; reason: Lean convention; same instances
--   - encoding: ω^{A′E} = (T ⊗ I^{A′})(Φ^{AA′}) → (I^{A′} ⊗ T)(Φ^{A′A}) on A′ × E; reason: Φ is symmetric under exchanging its two factors; same operator with the conditioning system second
--   - encoding: real bound 2^{−½H^ε_2(A′|E)_ω − ½H^ε_2(A|R)_ρ} + 8ε → [0, ∞]-valued with EReal smooth entropies and 2^{−∞} = 0; reason: H^ε_2 = +∞ when 0 ∈ B (ε ≥ 1); then the bound is 8ε
--   - encoding: ∫_{U(A)} · dU over the Haar measure → Bochner integral against the published normalized Haar probability measure on Matrix.unitaryGroup A ℂ; reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.8, p. 42

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Theorem 3.8** (p. 42), corrected: `Tr ω^{A′E} ⩽ 1`. Let `ρ^{AR}` be a density operator,
`T^{A→E}` a completely positive superoperator with `ω^{A′E} = (T ⊗ I^{A′})(Φ^{AA′})` of trace at
most one (`Tr T(π^A) ⩽ 1`, so that `ω` lies in the (sub)normalized domain of the smoothing ball,
Definition 2.14), and `ε > 0`. Then
`∫_{U(A)} ‖T(U · ρ^{AR}) − ω^E ⊗ ρ^R‖₁ dU ⩽ 2^{−½H^ε_2(A′|E)_ω − ½H^ε_2(A|R)_ρ} + 8ε` (3.47). -/
theorem theorem_3_8 {A E R : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R]
    (ρ : Matrix (A × R) (A × R) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix E E ℂ) (hT : IsCP T) (hω : (choiOmega T).trace.re ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
        QFairEx.ptraceLeft (choiOmega T) ⊗ₖ QFairEx.ptraceLeft ρ)
        ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * smoothH2 ε (choiOmega T)) -
          ((1 / 2 : ℝ) : EReal) * smoothH2 ε ρ) + ENNReal.ofReal (8 * ε) := by sorry

end DupuisDecoupling.Decoupling
