-- Prove2me | Theorems.hex_da.hex_31.Thm_SquareMaximality_Dual_abTwoForestCount_iso
-- name    : SquareMaximality.Dual.abTwoForestCount_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:57.370874+00:00
-- url     : https://prove2.me/theorems/da31632d-fec0-521a-a153-49958041d4d0
-- title:
--   Dual: ab Two Forest Count iso
-- statement:
--   The Dual construction uses the ab Two Forest Count iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1963-L1969
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L1963-L1969

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators Matrix
open Multigraph Multigraph.LabeledMultigraph
universe u

theorem SquareMaximality.Dual.abTwoForestCount_iso
    {V W : Type*} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (a b : V) :
    abTwoForestCount G a b = abTwoForestCount H (e a) (e b) := by sorry
