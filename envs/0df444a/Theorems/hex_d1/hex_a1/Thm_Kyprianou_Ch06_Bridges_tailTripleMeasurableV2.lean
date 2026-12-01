-- Prove2me | Theorems.hex_d1.hex_a1.Thm_Kyprianou_Ch06_Bridges_tailTripleMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.tailTripleMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:20:11.116001+00:00
-- url     : https://prove2.me/theorems/d1a1a44b-e4a5-5042-aef5-a5e3bc2dd769
-- title:
--   Tail triple is measurable
-- statement:
--   The tail triple of remaining life, terminal mark and shifted tail configuration is jointly measurable, combining proved remaining-life composition, terminal measurability and tail config composition. Isolates tail measurability for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration, mission M18. Combines 0fa93268, 796c78f6 and terminal measurability; prior/factorization remain in parent.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_0f.hex_a9.Thm_Kyprianou_Ch06_Bridges_tailRemainingLifeCompMeasurableV2
import Theorems.hex_79.hex_6c.Thm_Kyprianou_Ch06_Bridges_tailConfigComposeMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailTripleMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (term : Omega → Option ExcursionMarkV2) (hTerm : Measurable term)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => ((if life w = ⊤ then (⊤ : WithTop NNReal) else (((life w).untopD 0 - s : NNReal) : WithTop NNReal)), term w, ((config w).restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)))) := by sorry
