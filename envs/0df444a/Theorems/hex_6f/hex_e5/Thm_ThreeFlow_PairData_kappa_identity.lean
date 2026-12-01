-- Prove2me | Theorems.hex_6f.hex_e5.Thm_ThreeFlow_PairData_kappa_identity
-- name    : ThreeFlow.PairData.kappa_identity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:53.740171+00:00
-- url     : https://prove2.me/theorems/6fe5bb5b-b388-5e48-9697-ef8496416ed9
-- title:
--   Pair Data: kappa identity
-- statement:
--   The Pair Data construction uses the kappa identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L153-L179
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L153-L179

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}

theorem ThreeFlow.PairData.kappa_identity (h : PairData M u p q a b) (f' : E → ZMod 3) (v : V) :
    kappa M (liftVal M u p q b f') v p + kappa M (liftVal M u p q b f') v q =
      kappa (liftPair M u p q b) f' v p := by sorry
