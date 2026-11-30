-- Prove2me | Theorems.hex_6e.hex_0b.Thm_NUS_MinimalNUS_p_dvd_maximal_minor
-- name    : NUS.MinimalNUS.p_dvd_maximal_minor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:11:15.929863+00:00
-- url     : https://prove2.me/theorems/6e0b24d3-ea96-5d73-9a69-3ad4cbb56471
-- title:
--   Minimal NUS: p dvd maximal minor
-- statement:
--   **Lemma 1.3, final part.**  Every maximal minor of an `(n−1)`-row integer matrix
--   whose rows lie in the collision lattice is divisible by `p`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L433-L468
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L433-L468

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

theorem NUS.MinimalNUS.p_dvd_maximal_minor (P : S.Pairing)
    (v : Fin (n - 1) → (Fin n → ℤ)) (hv : ∀ r, v r ∈ S.colLat P)
    (cols : Fin (n - 1) ↪ Fin n) :
    (p : ℤ) ∣ (Matrix.of fun r l => v r (cols l)).det := by sorry
