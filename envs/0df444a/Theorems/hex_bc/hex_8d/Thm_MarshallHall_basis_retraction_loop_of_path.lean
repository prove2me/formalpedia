-- Prove2me | Theorems.hex_bc.hex_8d.Thm_MarshallHall_basis_retraction_loop_of_path
-- name    : MarshallHall.basis_retraction_loop_of_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:10:56.580375+00:00
-- url     : https://prove2.me/theorems/bc8de76c-58b1-5e91-8de3-4cada5da889e
-- title:
--   Marshall Hall: basis retraction loop of path
-- statement:
--   The Marshall Hall construction uses the basis retraction loop of path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L167-L200
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/CoreSupport.lean#L167-L200

import Definitions.hex_f1.hex_66.Def_MarshallHall_GraphBasis
import Definitions.hex_e5.hex_22.Def_MarshallHall_FreeFactor
import Definitions.hex_65.hex_00.Def_MarshallHall_CoreSupport
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
open MarshallHall
universe u
variable {G : Type u} [Groupoid.{u} G] [IsFreeGroupoid G]
attribute [local instance] _p2m_inst_isIso_of_symm
set_option backward.isDefEq.respectTransparency false

theorem MarshallHall.basis_retraction_loop_of_path
    {T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators G))}
    [Arborescence T]
    (P : Set (Quiver.Total (IsFreeGroupoid.Generators G)))
    {a : Symmetrify (IsFreeGroupoid.Generators G)}
    (p : @Path (Symmetrify (IsFreeGroupoid.Generators G))
      (symmetrifyQuiver (IsFreeGroupoid.Generators G))
      (show Symmetrify (IsFreeGroupoid.Generators G) from root T) a)
    (hp : ∀ {x y : IsFreeGroupoid.Generators G} (e : x ⟶ y),
      ⟨x, y, e⟩ ∈ P) :
    retractBasisElement (spanningTreeBasis T) (basisSupport (T := T) P)
        (IsFreeGroupoid.SpanningTree.loopOfHom T (symPathHom p)) =
      IsFreeGroupoid.SpanningTree.loopOfHom T (symPathHom p) := by sorry
