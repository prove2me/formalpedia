-- Prove2me | Theorems.hex_9c.hex_7a.Thm_SquareMaximality_Dual_twoForestResistance_eq_reachableComponent
-- name    : SquareMaximality.Dual.twoForestResistance_eq_reachableComponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:22:50.46698+00:00
-- url     : https://prove2.me/theorems/9c7a3d14-bdb1-5812-9f2f-d8c8b3089e53
-- title:
--   Dual: two Forest Resistance eq reachable Component
-- statement:
--   Components disjoint from `a,b` cancel exactly from the two-forest
--   ratio.  This is the componentwise bridge needed because a words-on-a-page
--   prefix retains every future vertex as an isolated vertex.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2010-L2054
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L2010-L2054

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

theorem SquareMaximality.Dual.twoForestResistance_eq_reachableComponent
    {V : Type*} [Fintype V] (G : SimpleGraph V) (a b : V)
    (habReach : G.Reachable a b) :
    twoForestResistance G a b =
      twoForestResistance (reachableComponentGraph G a)
        ⟨a, SimpleGraph.Reachable.refl a⟩ ⟨b, habReach⟩ := by sorry
