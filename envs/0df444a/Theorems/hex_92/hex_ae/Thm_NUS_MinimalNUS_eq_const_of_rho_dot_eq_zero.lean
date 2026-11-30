-- Prove2me | Theorems.hex_92.hex_ae.Thm_NUS_MinimalNUS_eq_const_of_rho_dot_eq_zero
-- name    : NUS.MinimalNUS.eq_const_of_rho_dot_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:01:44.198447+00:00
-- url     : https://prove2.me/theorems/92ae364b-025b-4089-ba57-d2ee71ac7c96
-- title:
--   Minimal NUS: eq const of rho dot eq zero
-- statement:
--   The Minimal NUS construction uses the eq const of rho dot eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L176-L277
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CollisionLattice.lean#L176-L277

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)

theorem NUS.MinimalNUS.eq_const_of_rho_dot_eq_zero (P : S.Pairing) (x : Fin n → ℚ)
    (hx : ∀ t, (fun k => ((S.rho P t k : ℤ) : ℚ)) ⬝ᵥ x = 0) (i j : Fin n) : x i = x j := by sorry
