-- Prove2me | Theorems.hex_ce.hex_a0.Thm_WeilConjectures_TraceFormula_Model_Cx_isQIso_of_bijective
-- name    : WeilConjectures.TraceFormula.Model.Cx.isQIso_of_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:35:11.207891+00:00
-- url     : https://prove2.me/theorems/cea0892a-0a91-5c4c-a0c9-985df36411be
-- title:
--   A chain map bijective on homology is a quasi-isomorphism
-- statement:
--   A chain map of concrete complexes inducing bijections on all homology groups is a quasi-isomorphism.
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Model
open Cx
universe u u' u'' v v' v''
variable {R : Type u} [CommRing R] {C : Cx.{u, v} R} {D : Cx.{u, v'} R} {E : Cx.{u, v''} R}
variable {f : ∀ i, C.X i →ₗ[R] D.X i}

theorem WeilConjectures.TraceFormula.Model.Cx.isQIso_of_bijective (hf : IsChain C D f) (hb : ∀ i, Function.Bijective (Hmap hf i)) :
    IsQIso C D f := by sorry
