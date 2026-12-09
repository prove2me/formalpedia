-- Prove2me | Theorems.hex_c7.hex_82.Thm_DupuisDecoupling_Decoupling_corollary_3_10
-- name    : DupuisDecoupling.Decoupling.corollary_3_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:13.778735+00:00
-- url     : https://prove2.me/theorems/c782f540-4e61-5da1-99ec-aa662f1babeb
-- title:
--   Corollary 3.10 — Fully Quantum Slepian–Wolf bound
-- statement:
--   Let $\rho^{AR}$ be a mixed state (density operator) and $A=A_1\otimes A_2$. Then
--   $$\int\big\|\mathrm{Tr}_{A_2}[U\cdot\rho^{AR}]-\pi^{A_1}\otimes\rho^R\big\|_1\,dU\le\sqrt{\frac{|A_1|}{|A_2|}2^{-H_2(A|R)_\rho}},$$
--   the integral over the normalized Haar measure on $\mathbb U(A)$.
--
--   Differences from the source:
--   - encoding: A = A₁ ⊗ A₂ → the index type A₁ × A₂, U ∈ U(A₁ × A₂); reason: Lean convention; same instances
--   - encoding: √(c · 2^{−H₂(A|R)_ρ}) → (c · 2^{−H₂(A|R)_ρ})^{1/2} in [0, ∞]; reason: H₂(A|R)_ρ is finite for a density operator; same value
--   - encoding: ∫_{U(A)} · dU over the Haar measure → Bochner integral against the published normalized Haar probability measure on Matrix.unitaryGroup A ℂ; reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Corollary 3.10, p. 45

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Corollary 3.10** (FQSW), p. 45. Let `ρ^{AR}` be a mixed state and `A = A₁ ⊗ A₂`. Then
`∫ ‖Tr_{A₂}[U · ρ^{AR}] − π^{A₁} ⊗ ρ^R‖₁ dU ⩽ √((|A₁|/|A₂|) 2^{−H₂(A|R)_ρ})` (3.50), Haar measure
on the unitary group of `A`. -/
theorem corollary_3_10 {A₁ A₂ R : Type} [Fintype A₁] [DecidableEq A₁] [Fintype A₂]
    [DecidableEq A₂] [Fintype R] [DecidableEq R]
    (ρ : Matrix ((A₁ × A₂) × R) ((A₁ × A₂) × R) ℂ) (hρ : LeftoverQKD.IsState ρ) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm
        (ptraceMid (conjFirst (U : Matrix (A₁ × A₂) (A₁ × A₂) ℂ) ρ) -
          maxMixed A₁ ⊗ₖ QFairEx.ptraceLeft ρ) ∂(QAdvFew.PoQOracle.Supplement.haarU (A₁ × A₂)))
      ≤ (ENNReal.ofReal ((Fintype.card A₁ : ℝ) / (Fintype.card A₂ : ℝ)) *
          LeftoverQKD.twoPow (-H2 ρ)) ^ (1 / 2 : ℝ) := by sorry

end DupuisDecoupling.Decoupling
