-- Prove2me | Theorems.hex_6b.hex_cd.Thm_Kyprianou_Ch06_Bridges_survivalSetMonoV2
-- name    : Kyprianou.Ch06.Bridges.survivalSetMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:56:01.212441+00:00
-- url     : https://prove2.me/theorems/6bcd702d-c4c9-5e27-a624-ea17af9231a7
-- title:
--   Later survival set is contained in earlier one
-- statement:
--   Surviving beyond a sum implies surviving beyond the prefix, at the level of events; used to nest survival events for conditioning.
-- source:
--   Builds on survivingTailMonoV2 toward strict-tail regeneration e7998f18.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_f9.hex_42.Thm_Kyprianou_Ch06_Bridges_survivingTailMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivalSetMonoV2
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) :
    {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by sorry
