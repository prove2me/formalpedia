-- Prove2me | Theorems.hex_d2.hex_1d.Thm_FoxmanQFT_eq_3_3
-- name    : FoxmanQFT.eq_3_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:03.060238+00:00
-- url     : https://prove2.me/theorems/d21de4d6-b127-5347-8705-341cdfeb27da
-- title:
--   Eqs. (3.2)–(3.3) — Fourier norms and the QFT of a group algebra
-- statement:
--   Let $G$ be a finite group and $A=\mathbb C[G]$ with computational basis $G$, and fix a Fourier isomorphism whose irreps are unitary. Then every Fourier basis element satisfies
--   $$\|E^\rho_{ij}\|_2^2=\frac{d_\rho}{|G|},$$
--   and the Fourier transform of Definition 3.1 is the usual group QFT
--   $$\mathrm{FT}_{\mathbb C[G]}|g\rangle=\sum_{\rho\in\widehat G}\sqrt{\frac{d_\rho}{|G|}}\sum_{i,j=1}^{d_\rho}\rho(g)_{ij}|\rho,i,j\rangle .$$
--   The computation shows that even for group algebras the Fourier basis must be normalized in $\langle\cdot,\cdot\rangle_0$.
--
--   Differences from the source:
--   - reading: irreps of G (the third equality of (3.2) uses ρ(g⁻¹) = ρ(g)†) → the Fourier isomorphism takes every ρ(g) unitary; reason: the paper's computation assumes unitary irreps
--   - reading: the chain of equalities (3.2)–(3.3) and the displayed FT → the two end results: ‖E^ρ_ij‖² = d_ρ/|G| and the FT formula; reason: the intermediate expressions are steps of the computation
-- source:
--   Foxman, Nehoran, Ding, Efficient Quantum Fourier Transforms For Semisimple Algebras, arXiv:2605.05337v2, Eqs. (3.2)–(3.3) (group algebra norms, Section 3), p. 18

import Definitions.hex_f3.hex_f6.Def_SemisimpleQFT_Fourier

namespace FoxmanQFT

open SemisimpleQFT

/-- Eqs. (3.2)–(3.3) (arXiv:2605.05337v2, p. 18): for the group algebra `ℂ[G]` of a finite group
with computational basis `G` and a Fourier isomorphism by unitary irreps, every Fourier basis
element has `‖E^ρ_{ij}‖₂² = d_ρ/|G|`, and the Fourier transform of Definition 3.1 is the group
QFT `FT_{ℂ[G]}|g⟩ = Σ_ρ √(d_ρ/|G|) Σ_{i,j} ρ(g)_{ij} |ρ, i, j⟩`. -/
theorem eq_3_3 {G : Type} [Group G] [Fintype G] [DecidableEq G] {Λ J : Type*} [Fintype J]
    [DecidableEq J] (F : FourierData (MonoidAlgebra ℂ G) Λ J)
    (hU : ∀ g : G, F.rep (MonoidAlgebra.of ℂ G g) ∈ Matrix.unitaryGroup J ℂ) :
    ∀ p : F.Idx,
      (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)).norm (F.EI p) ^ 2 =
          (F.dim (F.lab p.row) : ℝ) / Fintype.card G ∧
      ∀ g : G,
        F.FT (CompBasis.ofBasis (MonoidAlgebra.basis G ℂ)) p g =
          ((Real.sqrt ((F.dim (F.lab p.row) : ℝ) / Fintype.card G) : ℝ) : ℂ) *
            F.rep (MonoidAlgebra.of ℂ G g) p.row p.col := by sorry

end FoxmanQFT
