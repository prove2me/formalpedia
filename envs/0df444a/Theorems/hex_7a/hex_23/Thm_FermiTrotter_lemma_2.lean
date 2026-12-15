-- Prove2me | Theorems.hex_7a.hex_23.Thm_FermiTrotter_lemma_2
-- name    : FermiTrotter.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:05.562198+00:00
-- url     : https://prove2.me/theorems/7a230b3a-91d0-5f09-90c1-00d73814cd5a
-- title:
--   Lemma 2 — diagonalization bound $\pm\|\mu\|\sum_jB_j^\dagger B_j$
-- statement:
--   For a finite family $\{B_j\}$ of square complex matrices and a Hermitian coefficient matrix $\mu$ with spectral norm $\|\mu\|$,
--   $$-\|\mu\|\sum_jB_j^\dagger B_j\le\sum_{j,k}\mu_{j,k}B_j^\dagger B_k\le\|\mu\|\sum_jB_j^\dagger B_j$$
--   (Eq. (49)) in the positive-semidefinite order.
--
--   Differences from the source:
--   - encoding: "finite lists of operators" → families indexed by a finite type ι of complex square matrices over any finite index type m; the order ≤ is Matrix.PosSemidef of the difference; reason: the paper's operators act on the finite-dimensional Fock space ℂ^{2^n}, a case of this
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Lemma 2 (p. 16)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Lemma 2** (diagonalization, p. 16). For a finite list of operators `{B_j}` and a Hermitian
coefficient matrix `µ` with spectral norm `‖µ‖`,
`−‖µ‖ Σ_j B†_jB_j ≤ Σ_{j,k} µ_{j,k} B†_jB_k ≤ ‖µ‖ Σ_j B†_jB_j` (Eq. (49)) in the
positive-semidefinite (Loewner) order. -/
theorem lemma_2 {ι m : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m]
    (mu : Matrix ι ι ℂ) (hmu : mu.IsHermitian) (B : ι → Matrix m m ℂ) :
    ((∑ j, ∑ k, mu j k • ((B j)ᴴ * B k)) +
        (opNorm mu : ℂ) • ∑ j, (B j)ᴴ * B j).PosSemidef ∧
    ((opNorm mu : ℂ) • (∑ j, (B j)ᴴ * B j) -
        ∑ j, ∑ k, mu j k • ((B j)ᴴ * B k)).PosSemidef := by sorry

end FermiTrotter
