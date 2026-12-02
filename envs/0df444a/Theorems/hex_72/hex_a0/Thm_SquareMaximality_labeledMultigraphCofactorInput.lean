-- Prove2me | Theorems.hex_72.hex_a0.Thm_SquareMaximality_labeledMultigraphCofactorInput
-- name    : SquareMaximality.labeledMultigraphCofactorInput
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:28:31.836602+00:00
-- url     : https://prove2.me/theorems/72a0234f-ea46-53b7-98fb-cc42e1c2bcb9
-- title:
--   Square Maximality: labeled Multigraph Cofactor Input
-- statement:
--   Kirchhoff's Matrix--Tree theorem for finite labelled multigraphs.
--   Parallel labels are counted separately and loops contribute zero incidence
--   columns, exactly matching `LabeledMultigraph.spanningTreeCount`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean#L129-L154
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeTheorem.lean#L129-L154

import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
import Definitions.hex_34.hex_44.Def_SquareMaximality_LinearAlgebra_GramCauchyBinet
import Definitions.hex_24.hex_5d.Def_SquareMaximality_Inputs_MatrixTreeTheorem
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open scoped BigOperators Matrix
universe uV uE

theorem SquareMaximality.labeledMultigraphCofactorInput :
    LabeledMultigraphCofactorInput.{uV, uE} := by sorry
