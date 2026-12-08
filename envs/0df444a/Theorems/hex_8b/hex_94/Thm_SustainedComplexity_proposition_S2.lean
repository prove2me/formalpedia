-- Prove2me | Theorems.hex_8b.hex_94.Thm_SustainedComplexity_proposition_S2
-- name    : SustainedComplexity.proposition_S2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:44.160732+00:00
-- url     : https://prove2.me/theorems/8b942b07-8224-565d-89aa-a664043ee8ca
-- title:
--   Proposition S2 — almost all Hamiltonians built from a Pauli set containing X_i, Z_i, Z_iZ_j, X_iZ_j have spectral ergodicity
-- statement:
--   Let $\mathcal P$ be a set of Pauli strings which contains all single-site $Z_i$ and $X_i$, as well as all nearest-neighbour $Z_iZ_j$ and $X_iZ_j$ strings. Then the set of coefficients $(c_P)_{P\in\mathcal P}\in[-1,1]^{|\mathcal P|}$ such that $H=\sum_{P\in\mathcal P}c_PP$ does not have spectral ergodicity has zero (Lebesgue) measure in $[-1,1]^{|\mathcal P|}$.
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - encoding: nearest-neighbour Z_iZ_j and X_iZ_j → Z_iZ_j and X_iZ_j for every ordered pair of vertices at graph distance 1; reason: both orders of the asymmetric X_iZ_j
--   - encoding: spectral ergodicity of H → some orthonormal eigenbasis of H has eigenvalues satisfying every k-th no-resonance condition; reason: the condition does not depend on the listing of the spectrum
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Proposition S2, SM p. 6 (PDF 15)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Proposition S2** (generic local Hamiltonians have spectral ergodicity).
arXiv:2609.26885v2, Proposition S2, SM p. 6 (PDF 15).

Let `𝒫` be a set of Pauli strings on the `D`-dimensional hypercubic lattice of side `L` (open or
periodic boundary conditions) that contains every single-site `X_i` and `Z_i` and every
nearest-neighbour `Z_i Z_j` and `X_i Z_j` (`d(i, j) = 1`). Then the coefficient tuples
`(c_P)_{P ∈ 𝒫} ∈ [−1, 1]^{|𝒫|}` whose Hamiltonian `H = ∑_{P ∈ 𝒫} c_P P` does not have spectral
ergodicity form a set of Lebesgue measure zero. -/
theorem proposition_S2 (D L : ℕ) (periodic : Bool) (Ps : Finset (PauliString (Site D L)))
    (hX : ∀ i : Site D L, (fun v => if v = i then (1 : Fin 4) else 0) ∈ Ps)
    (hZ : ∀ i : Site D L, (fun v => if v = i then (3 : Fin 4) else 0) ∈ Ps)
    (hZZ : ∀ i j : Site D L, latDist periodic i j = 1 →
      (fun v => if v = i then (3 : Fin 4) else if v = j then 3 else 0) ∈ Ps)
    (hXZ : ∀ i j : Site D L, latDist periodic i j = 1 →
      (fun v => if v = i then (1 : Fin 4) else if v = j then 3 else 0) ∈ Ps) :
    volume {c : Ps → ℝ | c ∈ coeffCube Ps ∧ ¬ HasSpectralErgodicity (hamOf Ps c)} = 0 := by sorry

end SustainedComplexity
