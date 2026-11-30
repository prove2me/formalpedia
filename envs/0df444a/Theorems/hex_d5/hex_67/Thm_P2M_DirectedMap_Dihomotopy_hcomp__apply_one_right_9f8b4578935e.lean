-- Prove2me | Theorems.hex_d5.hex_67.Thm_P2M_DirectedMap_Dihomotopy_hcomp__apply_one_right_9f8b4578935e
-- name    : P2M_DirectedMap_Dihomotopy_hcomp__apply_one_right_9f8b4578935e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:28:37.962135+00:00
-- url     : https://prove2.me/theorems/d567e9da-88f7-59b8-99e9-4f9be87b7ba3
-- title:
--   P2 M Directed Map Dihomotopy hcomp  apply one right 9f8b4578935e: P2 M Directed Map Dihomotopy hcomp  apply one right 9f8b4578935e
-- statement:
--   The P2 M Directed Map Dihomotopy hcomp  apply one right 9f8b4578935e construction uses the P2 M Directed Map Dihomotopy hcomp  apply one right 9f8b4578935e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_flip.lean#L150-L164
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_flip.lean#L150-L164

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
set_option autoImplicit true
universe u v
open DirectedSpace DirectedUnitInterval unitIAux DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)}
variable {x₀ x₁ x₂ y₀ y₁ y₂ : X}
variable {p₀ : Dipath x₀ x₁} {p₁ : Dipath x₁ x₂} {q₀ : Dipath y₀ y₁} {q₁ : Dipath y₁ y₂}

theorem P2M_DirectedMap_Dihomotopy_hcomp__apply_one_right_9f8b4578935e (F : Dihomotopy p₀.toDirectedMap q₀.toDirectedMap) (G : Dihomotopy p₁.toDirectedMap q₁.toDirectedMap)
  (h : (F.eval_at_right 1).toDirectedMap = (G.eval_at_right 0).toDirectedMap) (x : I) :
    (hcomp' F G h) (x, 1) = G (x, 1) := by sorry

alias «DirectedMap».«Dihomotopy».«hcomp'_apply_one_right» := P2M_DirectedMap_Dihomotopy_hcomp__apply_one_right_9f8b4578935e
