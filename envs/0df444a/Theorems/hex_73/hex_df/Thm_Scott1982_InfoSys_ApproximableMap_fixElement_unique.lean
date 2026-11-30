-- Prove2me | Theorems.hex_73.hex_df.Thm_Scott1982_InfoSys_ApproximableMap_fixElement_unique
-- name    : Scott1982.InfoSys.ApproximableMap.fixElement_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T04:20:28.598186+00:00
-- url     : https://prove2.me/theorems/73df3702-1cd5-5931-a3d7-5cdb56a689a2
-- title:
--   Approximable Map: fix Element unique
-- statement:
--   **Theorem 7.3.** Uniqueness of the least fixed-point operator on elements.
--
--   Source: https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L320-L326
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Fixpoint.lean#L320-L326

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

theorem Scott1982.InfoSys.ApproximableMap.fixElement_unique (f : ApproximableMap A A) (φ : A.Element)
    (hfix : f.toElement φ ≤ φ)
    (hleast : ∀ x : A.Element, f.toElement x ≤ x → φ ≤ x) :
    φ = fixElement A f := by sorry
