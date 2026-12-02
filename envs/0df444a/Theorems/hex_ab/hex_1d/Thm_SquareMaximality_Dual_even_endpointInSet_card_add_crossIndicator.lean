-- Prove2me | Theorems.hex_ab.hex_1d.Thm_SquareMaximality_Dual_even_endpointInSet_card_add_crossIndicator
-- name    : SquareMaximality.Dual.even_endpointInSet_card_add_crossIndicator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:32.455548+00:00
-- url     : https://prove2.me/theorems/ab1dda3e-fbf9-508c-a495-1b7f72e755e8
-- title:
--   Dual: even endpoint In Set card add cross Indicator
-- statement:
--   The Dual construction uses the even endpoint In Set card add cross Indicator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L3581-L3624
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L3581-L3624

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.even_endpointInSet_card_add_crossIndicator
    {V : Type*} [Fintype V] (C : Set V) (q : Sym2 V)
    (hq : ¬q.IsDiag) :
    Even (Nat.card {v : V // v ∈ q ∧ v ∈ C} +
      Nat.card {_u : Unit // sym2CrossesSet C q}) := by sorry
