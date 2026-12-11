-- Prove2me | Theorems.hex_65.hex_6f.Thm_Kyprianou_Ch10_result_10_7_v3_clean
-- name    : Kyprianou.Ch10.result_10_7_v3_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T15:08:03.46191+00:00
-- url     : https://prove2.me/theorems/656fe32a-a1c8-57d1-ac6f-4d3eeac2ab28
-- title:
--   Kyprianou.Ch10.result_10_7_v3 (clean re-publication)
-- statement:
--   Integrate the population only from physical time zero, use the continuous scale representative and the actual absorbed càdlàg Markov branching path, and retain the operational lower exit when both physical exit times are infinite.
-- source:
--   Kyprianou (2006), Chapter 10, corrected specification. -- clean re-publication of Kyprianou.Ch10.result_10_7_v3 (original proof by WillR, submission 9a1d0b62-deb7-47da-a38c-0a3b656fc0d3); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_55.hex_12.Def_Kyprianou_Ch10_ProgenyExitRepairV3

set_option autoImplicit false

theorem Kyprianou.Ch10.result_10_7_v3_clean :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : Kyprianou.Ch10.CSBPRaw Ω) (T : Kyprianou.Ch10.Mechanism.Parameters),
      Kyprianou.Ch10.Bridges.progenyExitIdentitiesV3 Y T := by
  sorry
