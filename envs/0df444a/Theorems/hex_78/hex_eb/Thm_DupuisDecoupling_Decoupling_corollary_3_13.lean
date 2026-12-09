-- Prove2me | Theorems.hex_78.hex_eb.Thm_DupuisDecoupling_Decoupling_corollary_3_13
-- name    : DupuisDecoupling.Decoupling.corollary_3_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:05:15.983109+00:00
-- url     : https://prove2.me/theorems/78eb6166-fd34-5c20-b678-42fdab3d952e
-- title:
--   Corollary 3.13 — FQSW/random-subspace blend (corrected: $V$ of rank $|E|$)
-- statement:
--   Let $\rho^{AR}$ be a density operator, $E=E_1\otimes E_2$, $V^{A\to E_1E_2}$ a partial isometry of rank $|E|$, and $\mathcal T^{A\to E_1}(\sigma^A)=\frac{|A|}{|E|}\mathrm{Tr}_{E_2}[V\cdot\sigma^A]$. Then
--   $$\int_{\mathbb U(A)}\big\|\mathcal T(U\cdot\rho^{AR})-\pi^{E_1}\otimes\rho^R\big\|_1\,dU\le\sqrt{\frac{|E_1|}{|E_2|}2^{-H_2(A|R)_\rho}}.$$
--
--   Differences from the source:
--   - correction: V a partial isometry → V a partial isometry of rank |E| = |E₁||E₂| (as in Corollaries 3.11–3.12); reason: the proof's H₂(A′|E₁)_{T(Φ)} = log|E₂| − log|E₁| needs Tr_{A′}T(Φ) = π^{E₁}, i.e. VV† = I^E. Counterexamples: V = 0 with |A| = |E₂| = 4, |E₁| = |R| = 1, ρ = π^A gives LHS 1 > RHS 1/4; an isometry V: ℂ → ℂ⁴ (full rank, |E| > |A|) with |E₁| = |R| = 1 gives LHS 3/4 > RHS 1/2; see DISPROOF.md
--   - encoding: T^{A→E₁} given by its formula → the formula written out in the integrand, Tr_{E₂} as a partial trace on (E₁ × E₂) × R; reason: T is determined by the formula; same operator
--   - encoding: √(c · 2^{−H₂(A|R)_ρ}) → (c · 2^{−H₂(A|R)_ρ})^{1/2} in [0, ∞]; reason: H₂(A|R)_ρ is finite for a density operator; same value
--   - encoding: ∫_{U(A)} · dU over the Haar measure → Bochner integral against the published normalized Haar probability measure on Matrix.unitaryGroup A ℂ; reason: the integrand is continuous on a compact group, hence integrable; same value
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Corollary 3.13, p. 47

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

namespace DupuisDecoupling.Decoupling

/-- **Corollary 3.13** (p. 47), corrected: `V` of rank `|E|`. Let `ρ^{AR}` be a density operator,
`E = E₁ ⊗ E₂`, `V^{A→E₁E₂}` a partial isometry of rank `|E|`, and
`T(σ^A) = (|A|/|E|) Tr_{E₂}[V · σ^A]`. Then
`∫_{U(A)} ‖T(U · ρ^{AR}) − π^{E₁} ⊗ ρ^R‖₁ dU ⩽ √((|E₁|/|E₂|) 2^{−H₂(A|R)_ρ})` (3.55). -/
theorem corollary_3_13 {A E₁ E₂ R : Type} [Fintype A] [DecidableEq A] [Fintype E₁]
    [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂] [Fintype R] [DecidableEq R]
    (ρ : Matrix (A × R) (A × R) ℂ) (hρ : LeftoverQKD.IsState ρ)
    (V : Matrix (E₁ × E₂) A ℂ) (hV : IsPartialIsometry V)
    (hrank : V.rank = Fintype.card (E₁ × E₂)) :
    ENNReal.ofReal (∫ U, WildeQIT.traceNorm
        (((Fintype.card A : ℂ) / (Fintype.card (E₁ × E₂) : ℂ)) •
            ptraceMid (conjFirst (V * (U : Matrix A A ℂ)) ρ) -
          maxMixed E₁ ⊗ₖ QFairEx.ptraceLeft ρ)
        ∂(QAdvFew.PoQOracle.Supplement.haarU A))
      ≤ (ENNReal.ofReal ((Fintype.card E₁ : ℝ) / (Fintype.card E₂ : ℝ)) *
          LeftoverQKD.twoPow (-H2 ρ)) ^ (1 / 2 : ℝ) := by sorry

end DupuisDecoupling.Decoupling
