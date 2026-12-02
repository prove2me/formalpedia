-- Prove2me | Theorems.hex_cc.hex_56.Thm_Kyprianou_Ch06_Bridges_shiftPairLifetimeMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T17:25:55.729466+00:00
-- url     : https://prove2.me/theorems/cc56a8b1-ee06-5328-b0ec-f44a7f718058
-- title:
--   Shifted excursion pair and lifetime projection are measurable
-- statement:
--   Shifting excursion labels by a fixed local-time level preserves measurability, and the lifetime coordinate of the mark remains measurable. The first part isolates the translated tail map used in strict-tail regeneration; the second isolates lifetime measurability needed for finite long-mark counts on bounded surviving intervals. This arithmetic-measurability step is required to prove the strict-tail regeneration parent e7998f18.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa and two-child architecture efec16bd. Measurability step isolating shifted-pair and lifetime projection for parent e7998f18-0818-5f67-b047-547b64287644. Reuses single-variable shift measurability 3bab75f0 and canonical mark projection measurability 98830390.

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.shiftPairLifetimeMeasurableV2 (s : NNReal) : Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ∧ Measurable (fun a : NNReal × ExcursionMarkV2 => excursionLifetimeV2 a.2) := by sorry
