-- Prove2me | Theorems.hex_a9.hex_2a.Thm_OneShotDecoupling_theorem_3_1
-- name    : OneShotDecoupling.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:27.30742+00:00
-- url     : https://prove2.me/theorems/a92a6a48-4bdb-5f69-be93-366023041db8
-- title:
--   Theorem 3.1 (Decoupling Theorem) — Haar-averaged decoupling error $\le2^{-\frac12H^\varepsilon_{\min}(A|E)_\rho-\frac12H^\varepsilon_{\min}(A|B)_\tau}+12\varepsilon$
-- statement:
--   Let $\varepsilon>0$, $\rho_{AE}\in\mathcal S_=(\mathcal H_{AE})$, and let $\mathcal T_{A\to B}$ be a CPM with Choi–Jamiołkowski representation $\tau_{AB}=J(\mathcal T)$ such that $\operatorname{Tr}(\tau_{AB})\le1$. Then
--   $$\int_{\mathbb U(A)}\big\|\mathcal T_{A\to B}(U_A\rho_{AE}U_A^\dagger)-\tau_B\otimes\rho_E\big\|_1\,dU\le2^{-\frac12H^\varepsilon_{\min}(A|E)_\rho-\frac12H^\varepsilon_{\min}(A|B)_\tau}+12\varepsilon,\qquad(23)$$
--   where $\int\cdot\,dU$ is the integral over the normalized Haar measure on the full unitary group of $\mathcal H_A$, $\tau_B=\operatorname{Tr}_A\tau_{AB}$, and $\|\cdot\|_1$ is the trace norm without a factor $1/2$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: real inequality with right side 2^{x} (x possibly −∞) → both sides in [0, ∞]: ENNReal.ofReal of the left side, LeftoverQKD.twoPow (2^{−∞} = 0) on the right; reason: the left side is a finite nonnegative real and the exponent is never +∞ on a normalized ρ, so the comparison is the printed one
--   - encoding: ∫ dU over the normalized Haar measure on the full unitary group of H_A → Bochner integral against the published haarU A (Mathlib Haar measure on Matrix.unitaryGroup A C normalized to total mass 1); reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Theorem 3.1, p. 9

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Theorem 3.1** (Decoupling Theorem), p. 9, (23). Let `ε > 0`, `ρ_AE ∈ S_=(H_AE)`, and let
`T_{A→B}` be a CPM with Choi–Jamiołkowski representation `τ_AB = J(T)` such that `Tr τ_AB ≤ 1`. Then
`∫_{𝕌(A)} ‖T_{A→B}(U_A ρ_AE U_A†) − τ_B ⊗ ρ_E‖₁ dU ≤ 2^{−½H^ε_min(A|E)_ρ − ½H^ε_min(A|B)_τ} + 12ε`,
the integral against the normalized Haar measure on the full unitary group of `H_A`.
(Compared in `[0, ∞]`; `2^{−∞} = 0`.) -/
theorem theorem_3_1 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ε : ℝ) (hε : 0 < ε) (ρ : Matrix (A × E) (A × E) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : IsCPM T) (hτ : (choi T).trace.re ≤ 1) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm (applyFirst T (conjFirst (U : Matrix A A ℂ) ρ) -
        QFairEx.ptraceLeft (choi T) ⊗ₖ QFairEx.ptraceLeft ρ) ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * LeftoverQKD.smoothHmin ε ρ) -
        ((1 / 2 : ℝ) : EReal) * LeftoverQKD.smoothHmin ε (choi T)) + ENNReal.ofReal (12 * ε) := by sorry

end OneShotDecoupling
