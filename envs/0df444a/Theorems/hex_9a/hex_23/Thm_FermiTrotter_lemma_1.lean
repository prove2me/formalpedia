-- Prove2me | Theorems.hex_9a.hex_23.Thm_FermiTrotter_lemma_1
-- name    : FermiTrotter.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:03.685486+00:00
-- url     : https://prove2.me/theorems/9a237b69-760b-599e-85f1-5b8d2f6e2c77
-- title:
--   Lemma 1 — operator Cauchy–Schwarz inequality
-- statement:
--   For finite families $\{B_j\}$, $\{C_j\}$ of square complex matrices indexed by the same finite set,
--   $$-\sum_{j,k}B_j^\dagger C_k^\dagger C_kB_j\le\sum_{j,k}B_j^\dagger C_k^\dagger C_jB_k\le\sum_{j,k}B_j^\dagger C_k^\dagger C_kB_j$$
--   (Eq. (46)) in the positive-semidefinite order.
--
--   Differences from the source:
--   - encoding: "finite lists of operators" → families indexed by a finite type ι of complex square matrices over any finite index type m; the order ≤ is Matrix.PosSemidef of the difference; reason: the paper's operators act on the finite-dimensional Fock space ℂ^{2^n}, a case of this
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Lemma 1 (p. 16)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Lemma 1** (operator Cauchy–Schwarz inequality, p. 16). For finite lists of operators
`{B_j}`, `{C_j}` with the same cardinality (one finite index type `ι`),
`−Σ_{j,k} B†_jC†_kC_kB_j ≤ Σ_{j,k} B†_jC†_kC_jB_k ≤ Σ_{j,k} B†_jC†_kC_kB_j` (Eq. (46)) in the
positive-semidefinite (Loewner) order. -/
theorem lemma_1 {ι m : Type} [Fintype ι] [Fintype m] [DecidableEq m]
    (B C : ι → Matrix m m ℂ) :
    ((∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C j * B k) +
        ∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C k * B j).PosSemidef ∧
    ((∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C k * B j) -
        ∑ j, ∑ k, (B j)ᴴ * (C k)ᴴ * C j * B k).PosSemidef := by sorry

end FermiTrotter
