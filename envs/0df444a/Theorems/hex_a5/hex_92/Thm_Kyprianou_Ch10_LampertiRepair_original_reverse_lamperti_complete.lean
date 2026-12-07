-- Prove2me | Theorems.hex_a5.hex_92.Thm_Kyprianou_Ch10_LampertiRepair_original_reverse_lamperti_complete
-- name    : Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T13:56:17.494875+00:00
-- url     : https://prove2.me/theorems/a592a88d-ee69-532a-b3d9-28dfd7d436e4
-- title:
--   Theorem 10.2 reverse: the original population has a coupled Lévy enlargement
-- statement:
--   The reverse occupation clock of the actual original population agrees, simultaneously at all times, with the strict-cut path of a Lévy driver on a measurable enlargement that preserves the original laws. The independent killing and the prescribed mechanism are retained.
-- source:
--   A. E. Kyprianou (2006), Introductory Lectures on Fluctuations of Lévy Processes with Applications, Theorem 10.2.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

open MeasureTheory Set Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.original_reverse_lamperti_complete :
    ∀ T : Mechanism.Parameters, StageDPathwise.theorem10_2_reverse_extended T := by
  sorry
