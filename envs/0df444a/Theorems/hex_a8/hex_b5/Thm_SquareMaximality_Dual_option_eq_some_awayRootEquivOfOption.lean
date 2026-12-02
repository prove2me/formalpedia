-- Prove2me | Theorems.hex_a8.hex_b5.Thm_SquareMaximality_Dual_option_eq_some_awayRootEquivOfOption
-- name    : SquareMaximality.Dual.option_eq_some_awayRootEquivOfOption
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:32.476257+00:00
-- url     : https://prove2.me/theorems/a8b5b876-09f8-5ab2-b403-8c1bea543bca
-- title:
--   Dual: option eq some away Root Equiv Of Option
-- statement:
--   The Dual construction uses the option eq some away Root Equiv Of Option property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L877-L885
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/BoundaryDeterminants.lean#L877-L885

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexFintype
attribute [local instance] SquareMaximality.Dual.canonicalBoundaryContractedVertexDecidableEq

theorem SquareMaximality.Dual.option_eq_some_awayRootEquivOfOption {C U : Type*}
    (e : C ≃ Option U) (root : C) (hroot : e root = none)
    (c : {c : C // c ≠ root}) :
    e c.1 = some (awayRootEquivOfOption e root hroot c) := by sorry
