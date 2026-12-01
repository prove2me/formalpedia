-- Prove2me | Theorems.hex_b1.hex_e1.Thm_SixFlow_Tutte_sum_symm_eq_zero
-- name    : SixFlow.Tutte.sum_symm_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:53:54.331503+00:00
-- url     : https://prove2.me/theorems/b1e139c5-6634-58b3-b3ed-1c75bcc013f2
-- title:
--   Tutte: sum symm eq zero
-- statement:
--   The Tutte construction uses the sum symm eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L66-L71
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowTutte.lean#L66-L71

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

theorem SixFlow.Tutte.sum_symm_eq_zero (ψ : G.Dart → ℤ) (ha : ∀ d, ψ d.symm = -ψ d) : ∑ d, ψ d = 0 := by sorry
