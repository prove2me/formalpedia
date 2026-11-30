-- Prove2me | Theorems.hex_56.hex_a1.Thm_NUS_MinimalNUS_p_dvd_det_mul
-- name    : NUS.MinimalNUS.p_dvd_det_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:09:29.060864+00:00
-- url     : https://prove2.me/theorems/56a19ac9-1c69-460c-bdae-50574eab08e0
-- title:
--   Minimal NUS: p dvd det mul
-- statement:
--   Generalization of `p_dvd_maximal_minor`: for an arbitrary integer matrix `U`,
--   `p` divides `det (V * U)` whenever the `n − 1` rows of `V` lie in the collision
--   lattice.  Maximal minors are the case of column-selection matrices; this form also
--   covers arbitrary (e.g. unimodular) column operations, as needed in Section 5.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L474-L507
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L474-L507

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
variable [Fact p.Prime]

theorem NUS.MinimalNUS.p_dvd_det_mul (P : S.Pairing)
    (v : Fin (n - 1) → (Fin n → ℤ)) (hv : ∀ r, v r ∈ S.colLat P)
    (U : Matrix (Fin n) (Fin (n - 1)) ℤ) :
    (p : ℤ) ∣ (Matrix.of v * U).det := by sorry
