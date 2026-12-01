-- Prove2me | Theorems.hex_59.hex_11.Thm_ThreeFlow_sum_kappa_ends
-- name    : ThreeFlow.sum_kappa_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:32.053199+00:00
-- url     : https://prove2.me/theorems/5911f753-56eb-5eee-b72c-154bb2e52c86
-- title:
--   Three Flow: sum kappa ends
-- statement:
--   The Three Flow construction uses the sum kappa ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L31-L45
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L31-L45

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.sum_kappa_ends {M : MG V E} {e : E} {a b : V} (h : Ends M e a b) (hab : a ≠ b)
    (g : E → ZMod 3) (A : Finset V) :
    ∑ v ∈ A, kappa M g v e = (if a ∈ A then kappa M g a e else 0) +
      (if b ∈ A then kappa M g b e else 0) := by sorry
