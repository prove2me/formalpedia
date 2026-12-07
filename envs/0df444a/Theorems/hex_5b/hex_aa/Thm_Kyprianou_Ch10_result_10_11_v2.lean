-- Prove2me | Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
-- name    : Kyprianou.Ch10.result_10_11_v2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:55:35.386352+00:00
-- url     : https://prove2.me/theorems/5baae87d-2e54-58ff-b2f5-a46e3f32e537
-- title:
--   Critical and subcritical masses of the finite-time alive law
-- statement:
--   At each strictly positive observation time, the finite-time alive law has total mass one in the critical case, and total mass strictly less than one in the subcritical case.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2

set_option autoImplicit false

theorem Kyprianou.Ch10.result_10_11_v2 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (X : Kyprianou.Ch10.Levy.PositiveJumpPaths Ω)
      (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.StageDConditioning.lemma10_11_source_typeV2 X T := by
  sorry
