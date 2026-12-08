-- Prove2me | Theorems.hex_8e.hex_62.Thm_SustainedComplexity_lemma_S4
-- name    : SustainedComplexity.lemma_S4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:23.697404+00:00
-- url     : https://prove2.me/theorems/8e6283ce-3c9c-5630-8f7e-1a5f919752e8
-- title:
--   Lemma S4 — Pr_{ψ∼E_Haar^{⊗n}}[ψ_ℛ ∈ E_R] > (1 − 4h_min²/ζ²)(h_min/(4^{𝒱+1}e𝒱))^{(|β|/β_th)n + 4𝒱}
-- statement:
--   Let $H$ satisfy (P1)-(P3) (range $r\ge1$, $h_{\min}>0$), $|\beta|<\beta_c$, $\delta\ge2^{2\mathcal V+1}$ and $\zeta\in[\sqrt{8/3}\,4^{\mathcal V},\delta-2]$. Let $x_*$ be the greater solution of $xe^{-x}=h_{\min}/(4^{\mathcal V+1}e\mathcal V)$, $w=h_{\min}/x_*$, $m=\lceil|E(\beta)|/(h_{\min}-w)\rceil$ (Eqs. (94)-(95)), and $R$ a set of $m$ vertices whose $\operatorname{supp}(H_i)$, $i\in R$, are pairwise at distance at least $r+1$. With $H_R=\sum_{i\in R}H_i$, $\mathcal R=\bigcup_{i\in R}\operatorname{supp}(H_i)$ and $\mathcal E_R=\{\psi\in\mathcal E_{\rm Haar}^{\otimes|\mathcal R|}:|\langle\psi|H_R|\psi\rangle-E(\beta)|<\frac\zeta2\sqrt n+2h_{\min}\}$ (Eq. (98)): $\Pr_{\psi\sim\mathcal E_{\rm Haar}^{\otimes n}}[\psi_{\mathcal R}\in\mathcal E_R]>\big(1-\frac{4h_{\min}^2}{\zeta^2}\big)\big(\frac{h_{\min}}{4^{\mathcal V+1}e\mathcal V}\big)^{(|\beta|/\beta_{\rm th})n+4\mathcal V}$ (Eq. (99)).
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - reading: 𝒱 = number of vertices inside a ball of radius r in the lattice Λ → 𝒱 = #{z ∈ ℤ^D : ‖z‖₁ ≤ r} (ballCount D r); reason: the paper uses 𝒱 as a lattice constant with 2Dr + 1 ≤ 𝒱 ≤ (2r + 1)^D; every ball of the finite lattice has at most 𝒱 vertices
--   - reading: the set R and ζ fixed in the text (Eqs. (94)-(98)) → every set R of m vertices with pairwise support distance ≥ r + 1 and every ζ ∈ [√(8/3) 4^𝒱, δ − 2], δ ≥ 2^{2𝒱+1}; reason: the text chooses an arbitrary such R and ζ; the lemma is about that choice
--   - encoding: x_* the greater solution of x e^{−x} = h_min/(4^{𝒱+1}e𝒱) → x_* ≥ 1 with x_* e^{−x_*} = h_min/(4^{𝒱+1}e𝒱); reason: x e^{−x} increases on [0, 1] and decreases on [1, ∞), so the greater solution is the unique one ≥ 1
--   - encoding: Pr_{ψ∼E_Haar^{⊗n}}[ψ_ℛ ∈ E_R] → E_0-probability that |⟨ψ|H_R|ψ⟩ − E(β)| < (ζ/2)√n + 2h_min for the product state ψ of all n qubits; reason: H_R acts only on ℛ, so the energy depends only on the factors on ℛ, whose law is E_Haar^{⊗|ℛ|}
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S4, SM p. 17 (PDF 26); Eqs. (94)-(98), SM pp. 16-17 (PDF 25-26)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S4.** arXiv:2609.26885v2, Lemma S4, SM p. 17 (PDF 26), with the objects of
Eqs. (94)-(98), SM pp. 16-17 (PDF 25-26).

Let `H = ∑ c_P P` satisfy (P1)-(P3) (range `r ≥ 1`, constant `h_min > 0`), `|β| < β_c`,
`δ ≥ 2^{2𝒱+1}` and `ζ ∈ [√(8/3) 4^𝒱, δ − 2]`. Let `x_*` be the greater solution of
`x e^{−x} = h_min/(4^{𝒱+1} e 𝒱)` (the one with `x_* ≥ 1`), `w = h_min/x_*`,
`m = ⌈|E(β)|/(h_min − w)⌉`, and `R` a set of `m` vertices whose `supp(H_i)` (`H_i` the sum of the
Pauli terms of `H` supported in `B_r(i)`) are pairwise at distance at least `r + 1`. With
`H_R = ∑_{i∈R} H_i` and `E_R` the product states on `ℛ = ⋃_{i∈R} supp(H_i)` with
`|⟨ψ|H_R|ψ⟩ − E(β)| < (ζ/2)√n + 2h_min` (Eq. (98)),
`Pr_{ψ∼E_Haar^{⊗n}}[ψ_ℛ ∈ E_R] > (1 − 4h_min²/ζ²)(h_min/(4^{𝒱+1} e 𝒱))^{(|β|/β_th)n + 4𝒱}`
(Eq. (99)). -/
theorem lemma_S4 (D L : ℕ) (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) (hc : SatisfiesP123 periodic r hmin c)
    (β : ℝ) (hβ : |β| < betaC D r hmin)
    (δ : ℝ) (hδ : (2 : ℝ) ^ (2 * ballCount D r + 1) ≤ δ)
    (ζ : ℝ) (hζ₁ : Real.sqrt (8 / 3) * (4 : ℝ) ^ ballCount D r ≤ ζ) (hζ₂ : ζ ≤ δ - 2)
    (xs : ℝ) (hxs₁ : 1 ≤ xs)
    (hxs : xs * Real.exp (-xs) =
      hmin / ((4 : ℝ) ^ (ballCount D r + 1) * Real.exp 1 * (ballCount D r : ℝ)))
    (R : Finset (Site D L))
    (hRcard : R.card = ⌈|thermalEnergy β (pauliHam c)| / (hmin - hmin / xs)⌉₊)
    (hRsep : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ∀ a ∈ localTermSupp periodic r c i,
      ∀ b ∈ localTermSupp periodic r c j, r + 1 ≤ latDist periodic a b) :
    (1 - 4 * hmin ^ 2 / ζ ^ 2) *
        (hmin / ((4 : ℝ) ^ (ballCount D r + 1) * Real.exp 1 * (ballCount D r : ℝ))) ^
          (|β| / betaTh D r hmin * (Fintype.card (Site D L) : ℝ) + 4 * (ballCount D r : ℝ)) <
      (ensE0 (Site D L) {w | |energy (∑ i ∈ R, localTerm periodic r c i) (prodVec w) -
          thermalEnergy β (pauliHam c)| <
        ζ / 2 * Real.sqrt (Fintype.card (Site D L)) + 2 * hmin}).toReal := by sorry

end SustainedComplexity
