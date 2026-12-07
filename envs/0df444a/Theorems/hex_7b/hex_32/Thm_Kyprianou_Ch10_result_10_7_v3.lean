-- Prove2me | Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
-- name    : Kyprianou.Ch10.result_10_7_v3
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:40:24.502652+00:00
-- url     : https://prove2.me/theorems/7b329d57-d70d-541c-8612-0091673c1297
-- title:
--   Theorem 10.7: stopped progeny transforms on nonnegative time
-- statement:
--   Integrate the population only from physical time zero, use the continuous scale representative and the actual absorbed càdlàg Markov branching path, and retain the operational lower exit when both physical exit times are infinite.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

theorem Kyprianou.Ch10.result_10_7_v3 :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  sorry
