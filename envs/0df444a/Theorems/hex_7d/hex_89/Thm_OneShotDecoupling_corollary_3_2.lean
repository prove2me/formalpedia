-- Prove2me | Theorems.hex_7d.hex_89.Thm_OneShotDecoupling_corollary_3_2
-- name    : OneShotDecoupling.corollary_3_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:06.541665+00:00
-- url     : https://prove2.me/theorems/7d89fd76-5ab5-5513-9c6f-18e7650fc240
-- title:
--   Corollary 3.2 — decoupling for covariant $\mathcal T$ without a random unitary
-- statement:
--   Let $\varepsilon>0$, $\rho_{AE}\in\mathcal S_=(\mathcal H_{AE})$ and $\mathcal T_{A\to B}$ a CPM with $\tau_{AB}=J(\mathcal T)$, $\operatorname{Tr}\tau_{AB}\le1$. Assume that for every unitary channel $\mathcal U_A$ there is a unitary channel $\mathcal V_B$ with $\mathcal V_B\circ\mathcal T_{A\to B}=\mathcal T_{A\to B}\circ\mathcal U_A$. Then $\|\mathcal T_{A\to B}(\rho_{AE})-\tau_B\otimes\rho_E\|_1\le2^{-\frac12H^\varepsilon_{\min}(A|E)_\rho-\frac12H^\varepsilon_{\min}(A|B)_\tau}+12\varepsilon$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_A (Sec. 2.1 standing assumption) → C^A for a finite type A; operators Matrix A A C, bipartite operators on A × B (Kronecker order); reason: every finite-dimensional Hilbert space is isometric to C^d and all quantities are basis independent; same instances
--   - encoding: entropies with values in R ∪ {±∞} (log 0 = −∞, sup over an empty set) → EReal-valued entropies (published LeftoverQKD.minEntropy / smoothHmin, local Hmax, H2, smoothHmax); reason: Lean convention for the extended reals; no junk value of R-valued sSup, sInf or log enters; same instances
--   - encoding: real inequality with right side 2^{x} (x possibly −∞) → both sides in [0, ∞]: ENNReal.ofReal of the left side, LeftoverQKD.twoPow (2^{−∞} = 0) on the right; reason: the left side is a finite nonnegative real and the exponent is never +∞ on a normalized ρ, so the comparison is the printed one
--   - encoding: unitary channels U_A, V_B → X ↦ U X U† for U in Matrix.unitaryGroup A C (and V for B); reason: a unitary channel is conjugation by a unitary; same instances
-- source:
--   Dupuis, Berta, Wullschleger, Renner, One-Shot Decoupling, arXiv:1012.6044v3, Corollary 3.2, p. 9

import Mathlib
import Definitions.hex_c2.hex_0b.Def_OneShotDecoupling_Entropies

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

namespace OneShotDecoupling

/-- **Corollary 3.2**, p. 9, (25). Let `ε > 0`, `ρ_AE ∈ S_=(H_AE)`, and let `T_{A→B}` be a CPM
with `τ_AB = J(T)` and `Tr τ_AB ≤ 1`. Assume that for every unitary channel `U_A` there is a unitary
channel `V_B` with `V_B ∘ T_{A→B} = T_{A→B} ∘ U_A`. Then
`‖T_{A→B}(ρ_AE) − τ_B ⊗ ρ_E‖₁ ≤ 2^{−½H^ε_min(A|E)_ρ − ½H^ε_min(A|B)_τ} + 12ε`. -/
theorem corollary_3_2 {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype E]
    [DecidableEq E]
    (ε : ℝ) (hε : 0 < ε) (ρ : Matrix (A × E) (A × E) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (T : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) (hT : IsCPM T) (hτ : (choi T).trace.re ≤ 1)
    (hcov : ∀ U ∈ Matrix.unitaryGroup A ℂ, ∃ V ∈ Matrix.unitaryGroup B ℂ,
      ∀ X : Matrix A A ℂ, V * T X * Vᴴ = T (U * X * Uᴴ)) :
    ENNReal.ofReal (WildeQIT.traceNorm (applyFirst T ρ -
        QFairEx.ptraceLeft (choi T) ⊗ₖ QFairEx.ptraceLeft ρ))
      ≤ LeftoverQKD.twoPow (-(((1 / 2 : ℝ) : EReal) * LeftoverQKD.smoothHmin ε ρ) -
        ((1 / 2 : ℝ) : EReal) * LeftoverQKD.smoothHmin ε (choi T)) + ENNReal.ofReal (12 * ε) := by sorry

end OneShotDecoupling
