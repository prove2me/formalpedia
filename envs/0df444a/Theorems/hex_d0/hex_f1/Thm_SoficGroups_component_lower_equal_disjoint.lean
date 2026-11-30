-- Prove2me | Theorems.hex_d0.hex_f1.Thm_SoficGroups_component_lower_equal_disjoint
-- name    : SoficGroups.component_lower_equal_disjoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:19.999052+00:00
-- url     : https://prove2.me/theorems/d0f17f25-3596-4f87-b64f-f58feca4520e
-- title:
--   SoficGroups.component_lower_equal_disjoint
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open Filter Topology
universe u v w
open scoped Pointwise commutatorElement symmDiff

theorem SoficGroups.component_lower_equal_disjoint
    {V : Type*}
    (C : Finset V) (b : V → ℤ) (x : V) :
    Disjoint (C.filter fun z => b z < b x)
      (C.filter fun z => b z = b x) := by sorry
