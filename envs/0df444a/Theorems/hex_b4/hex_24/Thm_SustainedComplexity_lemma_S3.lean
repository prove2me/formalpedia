-- Prove2me | Theorems.hex_b4.hex_24.Thm_SustainedComplexity_lemma_S3
-- name    : SustainedComplexity.lemma_S3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:11.384194+00:00
-- url     : https://prove2.me/theorems/b42421c6-9b20-543e-a239-aabeb3ce002e
-- title:
--   Lemma S3 — |E(β)| ≤ n h_min |β|/(4𝒱β_th) for |β| < β_c
-- statement:
--   Let $H=\sum_Pc_PP$ on the $D$-dimensional hypercubic lattice satisfy (P1)-(P3) with range $r\ge1$ and constant $h_{\min}>0$. For $|\beta|<\beta_c$, $|E(\beta)|\le nh_{\min}\,|\beta|/(4\mathcal V\beta_{\rm th})$ (Eq. (76)).
--
--   Differences from the source:
--   - encoding: D-dimensional hypercubic lattice Λ with n vertices, periodic boundary conditions allowed → vertices Fin D → Fin L (n = L^D), ℓ¹ graph distance, open or periodic (Boolean parameter); reason: the paper's lattice; both boundary conditions are covered
--   - reading: 𝒱 = number of vertices inside a ball of radius r in the lattice Λ → 𝒱 = #{z ∈ ℤ^D : ‖z‖₁ ≤ r} (ballCount D r); reason: the paper uses 𝒱 as a lattice constant with 2Dr + 1 ≤ 𝒱 ≤ (2r + 1)^D; every ball of the finite lattice has at most 𝒱 vertices
--   - reading: |β|/4𝒱β_th → |β|/(4·𝒱·β_th); reason: typographic grouping; consistent with Eqs. (92) and (97) (page image PDF 23)
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Lemma S3, SM p. 14 (PDF 23)

import Mathlib
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice
set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace SustainedComplexity

open Classical MeasureTheory Filter

/-- **Lemma S3** (upper bound on thermal energy). arXiv:2609.26885v2, Lemma S3, SM p. 14 (PDF 23).

Let `H = ∑ c_P P` on the `D`-dimensional hypercubic lattice satisfy (P1)-(P3) with range `r ≥ 1` and
constant `h_min > 0`. For `|β| < β_c`, the thermal energy satisfies
`|E(β)| ≤ n h_min |β| / (4 𝒱 β_th)` (Eq. (76)). -/
theorem lemma_S3 (D L : ℕ) (periodic : Bool) (r : ℕ) (hmin : ℝ)
    (c : PauliString (Site D L) → ℝ) (hc : SatisfiesP123 periodic r hmin c)
    (β : ℝ) (hβ : |β| < betaC D r hmin) :
    |thermalEnergy β (pauliHam c)| ≤
      (Fintype.card (Site D L) : ℝ) * hmin *
        (|β| / (4 * (ballCount D r : ℝ) * betaTh D r hmin)) := by sorry

end SustainedComplexity
