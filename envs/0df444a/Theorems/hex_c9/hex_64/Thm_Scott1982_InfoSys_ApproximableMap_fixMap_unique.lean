-- Prove2me | Theorems.hex_c9.hex_64.Thm_Scott1982_InfoSys_ApproximableMap_fixMap_unique
-- name    : Scott1982.InfoSys.ApproximableMap.fixMap_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:22:44.324737+00:00
-- url     : https://prove2.me/theorems/c964b6e4-4684-41ac-9a19-406af1e64c83
-- title:
--   Approximable Map: fix Map unique
-- statement:
--   Uniqueness of `fix` as an approximable operator (Scott Thm 7.3).
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L329-L342
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L329-L342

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

theorem Scott1982.InfoSys.ApproximableMap.fixMap_unique (φ : ApproximableMap (functionSystem A A) A)
    (hpre : ∀ f : ApproximableMap A A,
      f.toElement (φ.toElement (approxMap_toElement A A f)) ≤
        φ.toElement (approxMap_toElement A A f))
    (hleast : ∀ f : ApproximableMap A A, ∀ x : A.Element,
      f.toElement x ≤ x → φ.toElement (approxMap_toElement A A f) ≤ x) :
    φ = fixMap A := by sorry
