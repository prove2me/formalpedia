-- Prove2me | Theorems.hex_a4.hex_69.Thm_PaperI_exists_mem_edgesIn
-- name    : PaperI.exists_mem_edgesIn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:45:05.544697+00:00
-- url     : https://prove2.me/theorems/a469bfca-f195-5bf4-b8b7-fa225c2d7e99
-- title:
--   Paper I: exists mem edges In
-- statement:
--   Every triangle of `G` contains an edge of `G`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L74-L81
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L74-L81

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem PaperI.exists_mem_edgesIn {t : Finset V} (ht : t ∈ G.cliqueFinset 3) :
    ∃ e, e ∈ edgesIn G t := by sorry
