-- Prove2me | Theorems.hex_b8.hex_d8.Thm_SustainedComplexity_proposition_S5
-- name    : SustainedComplexity.proposition_S5
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:43.870296+00:00
-- url     : https://prove2.me/theorems/b8d898de-5e3f-55a6-9376-098d0579d52e
-- title:
--   Proposition S5 — ψ ∼ E_{β,δ} is energy dispersed with probability > 1 − c e^{−ηn}, c = 4(4^{𝒱+1}e𝒱/h_min)^{4𝒱}
-- statement:
--   Let $H$ satisfy (P1)-(P3). For any inverse temperature $|\beta|<\beta_c$, with probability larger than $1-c\exp(-\eta n)$, for $c=4(4^{\mathcal V+1}e\mathcal V/h_{\min})^{4\mathcal V}$ and $0<\eta<\log(3/2)(1-|\beta|/\beta_c)$, a sampled state $\psi\sim\mathcal E_{\beta,\delta}$ is energy dispersed with $\gamma<(\log(3/2)(1-|\beta|/\beta_c)-\eta)/\log2$, for any $\delta\ge2^{2\mathcal V+1}$.
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - reading: 𝒱 = number of vertices inside a ball of radius r in the lattice Λ → 𝒱 = #{z ∈ ℤ^D : ‖z‖₁ ≤ r} (ballCount D r); reason: the paper uses 𝒱 as a lattice constant with 2Dr + 1 ≤ 𝒱 ≤ (2r + 1)^D; every ball of the finite lattice has at most 𝒱 vertices
--   - reading: ψ ∼ E_{β,δ} (Eq. (18): E_0 restricted to the energy window) → the law E_0 conditioned on the window (ProbabilityTheory.cond); probabilities as real numbers; reason: E_{β,δ} is a conditional law; a window of E_0-probability zero would give the zero measure and the stated probability lower bound would then fail unless vacuous
--   - generalization: ψ energy dispersed (D^eff_ψ ≥ 2^{γn} for the eigenstates of H) → D^eff_ψ ≥ 2^{γn} for every orthonormal eigenbasis of H simultaneously; reason: H may be degenerate, so D^eff depends on the basis; the paper's basis is one of them
--   - reading: is energy dispersed with γ < (log(3/2)(1 − |β|/β_c) − η)/log 2 → the probability bound for each such γ; reason: the event is monotone in γ; each admissible γ gives one statement
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Proposition S5, SM p. 14 (PDF 23)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Proposition S5** (typical product states are energy dispersed).
arXiv:2609.26885v2, Proposition S5, SM p. 14 (PDF 23).

Let `H = ∑ c_P P` satisfy (P1)-(P3) (range `r ≥ 1`, constant `h_min > 0`) and `|β| < β_c`. For
`c = 4 (4^{𝒱+1} e 𝒱/h_min)^{4𝒱}`, `0 < η < log(3/2)(1 − |β|/β_c)`, every
`γ < (log(3/2)(1 − |β|/β_c) − η)/log 2` and every `δ ≥ 2^{2𝒱+1}`: with probability larger than
`1 − c exp(−ηn)`, a state `ψ ∼ E_{β,δ}` is energy dispersed with constant `γ`
(`D^eff_ψ ≥ 2^{γn}` for every orthonormal eigenbasis of `H`). -/
theorem proposition_S5 (D L : ℕ) (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) (hc : SatisfiesP123 periodic r hmin c)
    (β : ℝ) (hβ : |β| < betaC D r hmin)
    (η : ℝ) (hη₀ : 0 < η) (hη : η < Real.log (3 / 2) * (1 - |β| / betaC D r hmin))
    (γ : ℝ) (hγ : γ < (Real.log (3 / 2) * (1 - |β| / betaC D r hmin) - η) / Real.log 2)
    (δ : ℝ) (hδ : (2 : ℝ) ^ (2 * ballCount D r + 1) ≤ δ) :
    1 - dispersionConst D r hmin * Real.exp (-η * (Fintype.card (Site D L) : ℝ)) <
      (ensEbd β δ (pauliHam c) {w | ∀ (u : Config (Site D L) → Config (Site D L) → ℂ)
          (E : Config (Site D L) → ℝ), IsONEigenbasis (pauliHam c) u E →
          (2 : ℝ) ^ (γ * (Fintype.card (Site D L) : ℝ)) ≤ effDim u (prodVec w)}).toReal := by sorry

end SustainedComplexity
