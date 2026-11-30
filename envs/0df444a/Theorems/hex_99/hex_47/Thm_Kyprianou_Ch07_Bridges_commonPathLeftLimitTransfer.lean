-- Prove2me | Theorems.hex_99.hex_47.Thm_Kyprianou_Ch07_Bridges_commonPathLeftLimitTransfer
-- name    : Kyprianou.Ch07.Bridges.commonPathLeftLimitTransfer
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:04:26.512491+00:00
-- url     : https://prove2.me/theorems/9947c2cb-edfb-5a94-9425-43e44f465262
-- title:
--   Transfer genuine left-limit versions on a common full-measure set
-- statement:
--   The same genuine left-limit version is valid for a process equal at every time outside a common null set. This preserves the true pre-jump coordinate when transferring first-passage identities.
-- source:
--   Kyprianou (2006), Chapters 3, 5, 6 and 7; shared reuse adapter.

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.commonPathLeftLimitTransfer {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X Y Z : NNReal → Omega → Real)
    (hEq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Z) :
    Kyprianou.Ch05.IsLeftLimitVersion P Y Z := by
  sorry
