-- Prove2me | Theorems.hex_5e.hex_c3.Thm_SixFlow_Tutte_sum_filter_symm
-- name    : SixFlow.Tutte.sum_filter_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:54.277623+00:00
-- url     : https://prove2.me/theorems/5ec3eeea-4a71-5cc7-b2b7-59f68ddda208
-- title:
--   Tutte: sum filter symm
-- statement:
--   The Tutte construction uses the sum filter symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L32-L35
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L32-L35

module
public import Mathlib
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.Tutte
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem SixFlow.Tutte.sum_filter_symm {M : Type*} [AddCommMonoid M] (f : G.Dart → M) (v : V) :
    ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.fst = v), f d.symm =
      ∑ d ∈ univ.filter (fun d : G.Dart ↦ d.snd = v), f d := by sorry
