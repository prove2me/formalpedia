-- Prove2me | Theorems.hex_96.hex_f5.Thm_QCatCVQC_lemma_10
-- name    : QCatCVQC.lemma_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:46.926937+00:00
-- url     : https://prove2.me/theorems/96f566b9-9ce3-5ad4-a214-205f98a576a6
-- title:
--   Lemma 10 — general-witness acceptance decomposition
-- statement:
--   Let $|\chi\rangle=|\chi_0\rangle|0\rangle_{anc}+|\chi_1\rangle|1\rangle_{anc}$ with $\|\chi_0\|^2+\|\chi_1\|^2=1$ and $|\phi_\mp\rangle=(|\chi_0\rangle\pm i|\chi_1\rangle)/\sqrt2$. Then
--
--   $$P_{\tilde V}(\chi)=\langle\phi_-|E_V|\phi_-\rangle+\langle\phi_+|E_V^*|\phi_+\rangle,$$
--
--   $E_V^*$ the entrywise complex conjugate. In particular, if $P_V(\psi)\le s$ for every normalized witness (a NO instance), then $P_{\tilde V}(\chi)\le s$.
--
--   Differences from the source:
--   - encoding: gates of the complex verifier → CNOT gates have distinct control and target (CGate.Valid); reason: well-formedness of a circuit
--   - reading: 'if x ∈ L_no and P_V(ψ) ≤ s for every normalized witness' → the hypothesis ∀ψ, P_V(ψ) ≤ s; reason: the NO-instance property is the only thing used
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 73 (PDF 76), Lemma 10

import Mathlib
import Definitions.hex_1d.hex_ad.Def_QCatCVQC_RealEnc_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

/-- **Lemma 10 (General-witness acceptance decomposition)** (arXiv:2602.09282v2, p. 73, PDF 76). Let
`|χ⟩ = |χ₀⟩|0⟩_anc + |χ₁⟩|1⟩_anc`, `‖χ₀‖² + ‖χ₁‖² = 1`, be any state of the witness and encoding-ancilla
registers, and `|φ_∓⟩ = (|χ₀⟩ ± i|χ₁⟩)/√2` (unnormalized). Then
`P_{\tilde V}(χ) = ⟨φ₋|E_V|φ₋⟩ + ⟨φ₊|E_V^*|φ₊⟩`, `E_V^*` the entrywise complex conjugate. In particular,
if `P_V(ψ) ≤ s` for every normalized witness `|ψ⟩` (as on a NO instance), then `P_{\tilde V}(χ) ≤ s`. -/
theorem lemma_10 (n k : ℕ) (gs : List (CGate (n + k))) (hgs : ∀ g ∈ gs, g.Valid) (h0 : 0 < n + k)
    (χ₀ χ₁ : Bits n → ℂ) (hχ : (star χ₀ ⬝ᵥ χ₀).re + (star χ₁ ⬝ᵥ χ₁).re = 1) :
    let χ : Bits n × Bool → ℂ := fun p => if p.2 then χ₁ p.1 else χ₀ p.1
    let φm : Bits n → ℂ := fun t => (χ₀ t + Complex.I * χ₁ t) / (Real.sqrt 2 : ℂ)
    let φp : Bits n → ℂ := fun t => (χ₀ t - Complex.I * χ₁ t) / (Real.sqrt 2 : ℂ)
    PVtilde n k gs h0 χ = expect (EV n k gs h0) φm + expect (conjEntry (EV n k gs h0)) φp ∧
    ∀ s : ℝ, (∀ ψ : Bits n → ℂ, IsUnitVec ψ → PV n k gs h0 ψ ≤ s) → PVtilde n k gs h0 χ ≤ s := by sorry

end QCatCVQC
