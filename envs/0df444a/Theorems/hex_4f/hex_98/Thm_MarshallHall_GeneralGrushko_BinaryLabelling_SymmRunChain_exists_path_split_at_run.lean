-- Prove2me | Theorems.hex_4f.hex_98.Thm_MarshallHall_GeneralGrushko_BinaryLabelling_SymmRunChain_exists_path_split_at_run
-- name    : MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.exists_path_split_at_run
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:14:51.3571+00:00
-- url     : https://prove2.me/theorems/4f986d19-b154-52b9-9f65-932474fadc2d
-- title:
--   Symm Run Chain: exists path split at run
-- statement:
--   The Symm Run Chain construction uses the exists path split at run property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L420-L437
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGraph.lean#L420-L437

import Definitions.hex_47.hex_fa.Def_MarshallHall_GrushkoFold
import Mathlib.Combinatorics.Quiver.Cast
import Mathlib.Combinatorics.Quiver.Symmetric
import Definitions.hex_98.hex_7c.Def_MarshallHall_GrushkoGraph
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u v
variable {G H : Type u} {V : Type v} [Group G] [Group H] [Quiver V]
  [HasInvolutiveReverse V]
open MarshallHall.GeneralGrushko.BinaryLabelling
variable (L : BinaryLabelling (G := G) (H := H) (V := V))

theorem MarshallHall.GeneralGrushko.BinaryLabelling.SymmRunChain.exists_path_split_at_run
    {a b : Symmetrify V} (c : SymmRunChain L a b)
    {r : SymmRunPiece L} (hr : r ∈ c.pieces) :
    ∃ p : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _) a r.source,
      ∃ q : @Quiver.Path (Symmetrify V) (@Quiver.symmetrifyQuiver V _)
        r.target b,
        c.path = p.comp (r.path.comp q) := by sorry
