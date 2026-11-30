-- Prove2me | Theorems.hex_91.hex_b9.Thm_NUS_exists_indep_family_of_finrank
-- name    : NUS.exists_indep_family_of_finrank
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:27:50.658933+00:00
-- url     : https://prove2.me/theorems/91b98a3f-95a5-4a76-a05c-9f2b99ef9fb0
-- title:
--   NUS: exists indep family of finrank
-- statement:
--   Select a prescribed number of independent members from a spanning family.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L148-L171
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L148-L171

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace

theorem NUS.exists_indep_family_of_finrank {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {ι : Type*} (g : ι → V) (d : ℕ)
    (hd : d ≤ Module.finrank F (Submodule.span F (Set.range g))) :
    ∃ t : Fin d → ι, LinearIndependent F (fun j => g (t j)) := by sorry
