-- Prove2me | Theorems.hex_9b.hex_67.Thm_Scott1982_InfoSys_ApproximableMap_fixChain_step_of_rel
-- name    : Scott1982.InfoSys.ApproximableMap.fixChain_step_of_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:21:16.009468+00:00
-- url     : https://prove2.me/theorems/9b67ef52-63f0-4a2c-a721-db5909bb21d1
-- title:
--   Approximable Map: fix Chain step of rel
-- statement:
--   Extend a chain by one `f`-step using a token from `approxMap_toElement f`.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L258-L290
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L258-L290

import Definitions.hex_44.hex_61.Def_Scott1982_Theorem72
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_bb.hex_d1.Def_Scott1982_Fixpoint
set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
open Scott1982.InfoSys.ApproximableMap

theorem Scott1982.InfoSys.ApproximableMap.fixChain_step_of_rel (f : ApproximableMap A A)
    {w : Finset (FunToken A A)} {n : Nat} {u v : Finset α}
    (hw : ↑w ⊆ (approxMap_toElement A A f).carrier)
    (hu : FixChain A w n u) (hrel : f.rel u v) :
    ∃ w' : Finset (FunToken A A),
      ↑w' ⊆ (approxMap_toElement A A f).carrier ∧
        FunCon A A w' ∧ FixChain A w' (n + 1) v := by sorry
