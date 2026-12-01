-- Prove2me | Theorems.hex_77.hex_32.Thm_Kyprianou_Ch06_Bridges_nEinfFiniteOfEqV2
-- name    : Kyprianou.Ch06.Bridges.nEinfFiniteOfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T01:30:59.649079+00:00
-- url     : https://prove2.me/theorems/7732175b-bea2-5333-9c24-9eb647ab0730
-- title:
--   Intensity of infinite set is finite from ofReal form
-- statement:
--   If the infinite-lifetime mass equals ofReal q then it is finite.
-- source:
--   Discharges n Einf < top in Theorem 6.15 from the ofReal characterisation.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_bf.hex_83.Thm_Kyprianou_Ch06_Bridges_ofRealLtTopV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.Bridges.nEinfFiniteOfEqV2
    (n : Measure Kyprianou.Ch06.ExcursionMarkV2) (q : Real)
    (h : n {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} = ENNReal.ofReal q) :
    n {z : Kyprianou.Ch06.ExcursionMarkV2 | Kyprianou.Ch06.excursionLifetimeV2 z = ⊤} < ⊤ := by sorry
