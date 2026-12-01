-- Prove2me | Theorems.hex_73.hex_bc.Thm_SixFlow_Tutte_countP_darts_fst_add
-- name    : SixFlow.Tutte.countP_darts_fst_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:53.508149+00:00
-- url     : https://prove2.me/theorems/73bc2d9c-51de-55b3-a2dd-29c1ab050a95
-- title:
--   Tutte: count P darts fst add
-- statement:
--   The Tutte construction uses the count P darts fst add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L56-L64
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L56-L64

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

theorem SixFlow.Tutte.countP_darts_fst_add {u w : V} (p : G.Walk u w) (v : V) :
    (p.darts.countP (fun d => decide (d.fst = v)) : ℤ) + (if w = v then 1 else 0) =
      (p.darts.countP (fun d => decide (d.snd = v)) : ℤ) + (if u = v then 1 else 0) := by sorry
