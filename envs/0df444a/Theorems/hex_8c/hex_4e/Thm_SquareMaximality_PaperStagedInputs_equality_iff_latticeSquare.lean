-- Prove2me | Theorems.hex_8c.hex_4e.Thm_SquareMaximality_PaperStagedInputs_equality_iff_latticeSquare
-- name    : SquareMaximality.PaperStagedInputs.equality_iff_latticeSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:13:50.645043+00:00
-- url     : https://prove2.me/theorems/8c4e970a-ed59-5a8d-b83d-6de23b0527ca
-- title:
--   Paper Staged Inputs: equality iff lattice Square
-- statement:
--   The Paper Staged Inputs construction uses the equality iff lattice Square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Staged.lean#L83-L88
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Staged.lean#L83-L88

import Definitions.hex_0c.hex_d2.Def_SquareMaximality_Main
import Definitions.hex_86.hex_e2.Def_SquareMaximality_Rectangle_Kernel
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Definitions.hex_fd.hex_3a.Def_SquareMaximality_Rectangle_SharpTrapezoid
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_60.hex_f0.Def_SquareMaximality_Staged
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.PaperStagedInputs

theorem SquareMaximality.PaperStagedInputs.equality_iff_latticeSquare
    (h : PaperStagedInputs)
    {n : ℕ} (hn : 0 < n) (S : Finset Point) (hcard : S.card = n ^ 2) :
    tau S = tauRect n n ↔ IsLatticeSquare S n := by sorry
