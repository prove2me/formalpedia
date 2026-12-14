-- Prove2me | Theorems.hex_bd.hex_02.Thm_RennerSymIndep_lemma_4
-- name    : RennerSymIndep.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:18:44.570042+00:00
-- url     : https://prove2.me/theorems/bd021341-0b50-5e94-b2a9-10ef0a24bdf5
-- title:
--   Lemma 4: the Haar twirl $\Gamma$ normalised by $\dim\mathrm{Sym}^n(\mathcal H)/\operatorname{tr}(P_{\mathrm{Sym}^n(\mathcal H)}A)$ acts as the identity on $\mathrm{Sym}^n(\mathcal H)$
-- statement:
--   Let $\mathcal H=\mathbb C^I$, let $A$ be an operator on $\mathcal H^{\otimes n}$ with $\operatorname{tr}(P_{\mathrm{Sym}^n(\mathcal H)}A)\neq0$, let $dU$ be the normalised Haar measure on the unitary group $\mathcal U(\mathcal H)$ (a left-invariant Borel probability measure), and define
--   $$\Gamma:=\frac{\dim(\mathrm{Sym}^n(\mathcal H))}{\operatorname{tr}(P_{\mathrm{Sym}^n(\mathcal H)}A)}\int U^{\otimes n}A(U^\dagger)^{\otimes n}\,dU .$$
--   Then $\Gamma P_{\mathrm{Sym}^n(\mathcal H)}=P_{\mathrm{Sym}^n(\mathcal H)}$, where $P_{\mathrm{Sym}^n(\mathcal H)}$ is the orthogonal projector onto the symmetric subspace of $\mathcal H^{\otimes n}$. (The integrand is continuous and bounded on $\mathcal U(\mathcal H)$, hence integrable.)
--
--   Differences from the source:
--   - encoding: Γ := dim(Sym^n(H))/tr(P_Sym A) · ∫…, for any operator A → premise tr(P_Sym A) ≠ 0; reason: excludes only the case where Γ divides by zero and is undefined (Lean's x/0 = 0 would make Γ = 0 and the claim false, since P_Sym ≠ 0); the paper applies the lemma with A = P^{k,0}_id, of trace 1 on Sym^k(H) (p. 7)
--   - encoding: dU, the normalised Haar measure on U(H) → any μ on Matrix.unitaryGroup I ℂ with a Borel σ-algebra that is a probability measure and left-invariant (IsNormalizedHaar); reason: on the compact metrizable group U(H) the left-invariant Borel probability measure is unique, so this is exactly dU
--   - encoding: a d-dimensional (complex) Hilbert space H, H^{⊗m}, operators on it → H = ℂ^I = EuclideanSpace ℂ I with I a finite type, d = Fintype.card I; H^{⊗m} = EuclideanSpace ℂ (Fin m → I); operators are matrices indexed by Fin m → I; reason: every d-dimensional complex Hilbert space is unitarily isomorphic to ℂ^I with |I| = d, and every clause is invariant under such an isomorphism
--   - encoding: operator-valued integral ∫ … dμ → matIntegral, the entrywise Bochner integral, with MatIntegrable (every entry integrable); reason: on the finite-dimensional space of matrices this is the Bochner integral of the operator-valued function for any norm; integrability is entrywise integrability
-- source:
--   arXiv:quant-ph/0703069v1, Lemma 4, p. 6

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_2d.hex_5e.Def_RennerSymIndep_Twirl

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory

namespace RennerSymIndep

/-- Lemma 4 (arXiv:quant-ph/0703069v1, p. 6). Let `A` be an operator on `H^{⊗n}`, `H = ℂ^I`, with
`tr(P_{Sym^n(H)} A) ≠ 0`, let `dU` be the normalised Haar measure on the unitary group `U(H)`
(a left-invariant Borel probability measure), and
`Γ := dim(Sym^n(H)) / tr(P_{Sym^n(H)} A) · ∫ U^{⊗n} A (U†)^{⊗n} dU`.
Then `Γ P_{Sym^n(H)} = P_{Sym^n(H)}`. (The integrand is continuous and bounded on `U(H)`, hence
integrable.) -/
theorem lemma_4 {I : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace (Matrix.unitaryGroup I ℂ)] [BorelSpace (Matrix.unitaryGroup I ℂ)]
    (μ : Measure (Matrix.unitaryGroup I ℂ)) (hμ : IsNormalizedHaar μ) (n : ℕ)
    (A : Matrix (Fin n → I) (Fin n → I) ℂ) (hA : (symProj I n * A).trace ≠ 0) :
    let Γ : Matrix (Fin n → I) (Fin n → I) ℂ :=
      ((Module.finrank ℂ (symSubspace I n) : ℂ) / (symProj I n * A).trace) •
        matIntegral μ fun U =>
          tensorPow (U : Matrix I I ℂ) n * A * tensorPow (U : Matrix I I ℂ)ᴴ n
    Γ * symProj I n = symProj I n := by sorry

end RennerSymIndep
