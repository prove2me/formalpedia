-- Prove2me | Theorems.hex_4f.hex_83.Thm_CumulantFermion_lemma_4_14
-- name    : CumulantFermion.lemma_4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:47.236481+00:00
-- url     : https://prove2.me/theorems/4f836c4f-339f-5744-b0c1-57aba708f733
-- title:
--   Lemma 4.14 (corrected: $r_1\ge1$) — $|h_{ij}|\le1$ and range $<r_1$ give $\|h\|\le C_dr_1^d$
-- statement:
--   For every $d$ there is $C_d>0$ such that for every finite $\Lambda\subset\mathbb Z^d$, every Hermitian $h$ on the modes $\Lambda\times\{\uparrow,\downarrow\}$ with $|h_{ij}|\le1$ for all $i,j$ and $h_{ij}=0$ unless $\mathrm{dist}(i,j)<r_1$, where $r_1\ge1$: $\|h\|\le C_dr_1^d$ (spectral norm).
--
--   Differences from the source:
--   - correction: r_1 > 0 unrestricted → r_1 ≥ 1; reason: false for r_1 → 0⁺: the two spin modes of one site are at distance 0 < r_1, so h = [[0,1],[1,0]] on them is allowed with ‖h‖ = 1 while C_d r_1^d → 0
--   - reading: dist = graph distance on the lattice Λ (Definition 3) → modeDist = ℓ¹ distance Σ_k |x_a(k) − x_b(k)| of the sites in ℤ^d, lifted to terms by the minimum over their sites; reason: the proofs count ℓ¹ spheres of ℤ^d (C'_d r^{d−1}); for an arbitrary Λ the induced graph distance can have larger spheres
--   - encoding: d the lattice dimension, C_d depending only on d → ∀ d : ℕ, ∃ C_d > 0 before all other data (d = 0 is the one-site lattice); reason: C_d is uniform in everything but d, as stated
--   - encoding: ‖h‖ → the spectral norm ‖toEuclideanCLM h‖; reason: operator norm on ℂ^Ω
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.14, p. 53

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.14**, for `r_1 ≥ 1`. For every `d` there is `C_d > 0` such that for every finite `Λ ⊂ ℤ^d`,
every Hermitian `h` on the modes `Λ × {↑,↓}` with `|h_ij| ≤ 1` and `h_ij = 0` unless `dist(i,j) < r_1`
(`r_1 ≥ 1`), the spectral norm satisfies `‖h‖ ≤ C_d r_1^d` (arXiv:2512.12010v2, Lemma 4.14, p. 53). -/
theorem lemma_4_14 (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
      ∀ r₁ : ℝ, 1 ≤ r₁ → (∀ i j, ‖h i j‖ ≤ 1) → (∀ i j, ¬ modeDist i j < r₁ → h i j = 0) →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) h‖ ≤ Cd * r₁ ^ d := by sorry

end CumulantFermion
