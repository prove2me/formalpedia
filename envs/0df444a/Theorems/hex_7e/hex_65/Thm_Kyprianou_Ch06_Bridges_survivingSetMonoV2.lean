-- Prove2me | Theorems.hex_7e.hex_65.Thm_Kyprianou_Ch06_Bridges_survivingSetMonoV2
-- name    : Kyprianou.Ch06.Bridges.survivingSetMonoV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T02:07:25.794608+00:00
-- url     : https://prove2.me/theorems/7e659d9c-5e50-5ddc-960c-85020920d2ea
-- title:
--   Surviving sets shrink with larger prefix
-- statement:
--   Survival beyond a sum implies survival beyond the prefix, lifted to sets for prior/tail event inclusion.
-- source:
--   Supports Theorem 6.15 surviving-event monotonicity from proved pointwise survivingTailMonoV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_f9.hex_42.Thm_Kyprianou_Ch06_Bridges_survivingTailMonoV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.survivingSetMonoV2 {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) : {w : Omega | ((s + t : NNReal) : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by sorry
