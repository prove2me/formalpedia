-- Prove2me | Theorems.hex_53.hex_82.Thm_ThreeFlow_kappa_ne_zero_of_crosses
-- name    : ThreeFlow.kappa_ne_zero_of_crosses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:22.982829+00:00
-- url     : https://prove2.me/theorems/538243f4-c25e-505b-82f4-33c7cbb5f919
-- title:
--   Three Flow: kappa ne zero of crosses
-- statement:
--   The Three Flow construction uses the kappa ne zero of crosses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L64-L66
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L64-L66

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.kappa_ne_zero_of_crosses {M : MG V E} {A : Finset V} {e : E} (h : Crosses M A e)
    {g : E → ZMod 3} (hg : g e ≠ 0) : ∑ v ∈ A, kappa M g v e ≠ 0 := by sorry
