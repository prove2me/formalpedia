-- Prove2me | Theorems.hex_6d.hex_a8.Thm_SixFlow_Tutte_augment
-- name    : SixFlow.Tutte.augment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:53.669001+00:00
-- url     : https://prove2.me/theorems/6da8509a-0302-53c8-9ed8-398d8514e901
-- title:
--   Tutte: augment
-- statement:
--   **Augmenting along a positive path.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L145-L222
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L145-L222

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

theorem SixFlow.Tutte.augment {k : ℕ} {φ : G.Dart → ZMod k} {ψ : G.Dart → ℤ} (hψ : Good k φ ψ)
    (hdvd : ∀ v, (k : ℤ) ∣ ex ψ v) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (hpos : ∀ d ∈ p.darts, 0 < ψ d) (hs : 0 < ex ψ s) (ht : ex ψ t < 0) :
    ∃ ψ', Good k φ ψ' ∧ pot ψ' < pot ψ := by sorry
