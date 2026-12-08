-- Prove2me | Theorems.hex_da.hex_c0.Thm_SustainedComplexity_lemma_S5
-- name    : SustainedComplexity.lemma_S5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:23.586649+00:00
-- url     : https://prove2.me/theorems/dac04a3e-3ba3-52f0-889e-535a25754fb7
-- title:
--   Lemma S5 — E_{ψ∼E_{β,δ}}[(D^eff_ψ)^{−1}] < 4(4^{𝒱+1}e𝒱/h_min)^{4𝒱}(2/3)^{(1−|β|/β_c)n}
-- statement:
--   Let $H$ satisfy (P1)-(P3) (range $r\ge1$, $h_{\min}>0$), $|\beta|<\beta_c$ and $\delta\ge2^{2\mathcal V+1}$. Then $\mathbb E_{\psi\sim\mathcal E_{\beta,\delta}}[(D^{\rm eff}_\psi)^{-1}]<4\big(\frac{4^{\mathcal V+1}e\mathcal V}{h_{\min}}\big)^{4\mathcal V}\big(\frac23\big)^{(1-|\beta|/\beta_c)n}$ (Eq. (111)).
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - reading: 𝒱 = number of vertices inside a ball of radius r in the lattice Λ → 𝒱 = #{z ∈ ℤ^D : ‖z‖₁ ≤ r} (ballCount D r); reason: the paper uses 𝒱 as a lattice constant with 2Dr + 1 ≤ 𝒱 ≤ (2r + 1)^D; every ball of the finite lattice has at most 𝒱 vertices
--   - reading: ψ ∼ E_{β,δ} (Eq. (18): E_0 restricted to the energy window) → the law E_0 conditioned on the window (ProbabilityTheory.cond); probabilities as real numbers; reason: E_{β,δ} is a conditional law; a window of E_0-probability zero would give the zero measure and the stated probability lower bound would then fail unless vacuous
--   - reading: E_{ψ∼E_{β,δ}}[(D^eff_ψ)^{−1}] (a conditional expectation, Eq. (112)) → also asserts that the energy window has positive E_0-probability and that ψ ↦ (D^eff_ψ)^{−1} is integrable; reason: the conditional expectation is defined only then; the proof bounds the window probability from below (Eq. (120)); this rules out a vacuous zero integral
--   - generalization: D^eff_ψ for the eigenstates of H → the bound for every orthonormal eigenbasis of H; reason: H may be degenerate here, so D^eff depends on the basis; the paper's basis is one of them (Proposition S4 holds for any orthonormal basis)
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S5, SM p. 19 (PDF 28)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S5** (exponential suppression of the average inverse effective dimension).
arXiv:2609.26885v2, Lemma S5, SM p. 19 (PDF 28).

Let `H = ∑ c_P P` satisfy (P1)-(P3) (range `r ≥ 1`, constant `h_min > 0`), `|β| < β_c` and
`δ ≥ 2^{2𝒱+1}`. Then `E_{β,δ}` is well defined (the energy window has positive probability under
`E_0`) and, for every orthonormal eigenbasis of `H` defining `D^eff_ψ`,
`E_{ψ∼E_{β,δ}}[(D^eff_ψ)^{−1}] < 4 (4^{𝒱+1} e 𝒱/h_min)^{4𝒱} (2/3)^{(1−|β|/β_c)n}` (Eq. (111)), the
integrand being integrable. -/
theorem lemma_S5 (D L : ℕ) (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) (hc : SatisfiesP123 periodic r hmin c)
    (β : ℝ) (hβ : |β| < betaC D r hmin)
    (δ : ℝ) (hδ : (2 : ℝ) ^ (2 * ballCount D r + 1) ≤ δ) :
    0 < (ensE0 (Site D L) (energyWindow β δ (pauliHam c))).toReal ∧
      ∀ (u : Config (Site D L) → Config (Site D L) → ℂ) (E : Config (Site D L) → ℝ),
        IsONEigenbasis (pauliHam c) u E →
        Integrable (fun w => (effDim u (prodVec w))⁻¹) (ensEbd β δ (pauliHam c)) ∧
        ∫ w, (effDim u (prodVec w))⁻¹ ∂(ensEbd β δ (pauliHam c)) <
          dispersionConst D r hmin *
            (2 / 3 : ℝ) ^ ((1 - |β| / betaC D r hmin) * (Fintype.card (Site D L) : ℝ)) := by sorry

end SustainedComplexity
