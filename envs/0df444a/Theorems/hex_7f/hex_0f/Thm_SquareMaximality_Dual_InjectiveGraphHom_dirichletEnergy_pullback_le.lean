-- Prove2me | Theorems.hex_7f.hex_0f.Thm_SquareMaximality_Dual_InjectiveGraphHom_dirichletEnergy_pullback_le
-- name    : SquareMaximality.Dual.InjectiveGraphHom.dirichletEnergy_pullback_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:23:19.743095+00:00
-- url     : https://prove2.me/theorems/7f0f4f3f-b1a2-5414-a5b3-ccf74e98761a
-- title:
--   Injective Graph Hom: dirichlet Energy pullback le
-- statement:
--   Adding vertices and edges increases Dirichlet energy after restriction
--   of a potential.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L766-L789
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rayleigh.lean#L766-L789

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
open SquareMaximality.Dual.InjectiveGraphHom
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem SquareMaximality.Dual.InjectiveGraphHom.dirichletEnergy_pullback_le
    [Fintype V] [Fintype W] (e : InjectiveGraphHom G H) (f : W → ℝ) :
    dirichletEnergy G (e.pullback f) ≤ dirichletEnergy H f := by sorry
