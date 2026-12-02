-- Prove2me | Theorems.hex_a9.hex_fa.Thm_MarshallHall_GeneralGrushko_terminal_euler_gives_separated_generators
-- name    : MarshallHall.GeneralGrushko.terminal_euler_gives_separated_generators
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:22:10.877055+00:00
-- url     : https://prove2.me/theorems/a9fadc5d-ccfe-5fab-9306-59bc32ec1e9b
-- title:
--   General Grushko: terminal euler gives separated generators
-- statement:
--   The General Grushko construction uses the terminal euler gives separated generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L131-L141
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoInvariant.lean#L131-L141

import Definitions.hex_da.hex_80.Def_MarshallHall_GrushkoRose
import Definitions.hex_ec.hex_15.Def_MarshallHall_GrushkoEdge
import Definitions.hex_6c.hex_b0.Def_MarshallHall_GrushkoInvariant
set_option autoImplicit true
open Function Monoid.Coprod Quiver
noncomputable section
open MarshallHall
open MarshallHall.GeneralGrushko
universe u
variable {G H : Type u} [Group G] [Group H]

theorem MarshallHall.GeneralGrushko.terminal_euler_gives_separated_generators {V : Type u} [Fintype V]
    [qV : Quiver V] [hV : HasInvolutiveReverse V]
    [∀ a b : V, Fintype (a ⟶ b)] {n : ℕ}
    (M : MarkedBinaryGraph (G := G) (H := H) (V := V) n)
    (hfree : ReverseFree (V := V)) (hgen : M.IsGenerating)
    (hEuler : Fintype.card (AllArrow (V := V)) ≤
      2 * (n + Fintype.card V - 1))
    (hone : Fintype.card V = 1) :
    ∃ s : Fin n → Sum G H,
      Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤ := by sorry
