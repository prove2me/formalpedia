-- Prove2me | Theorems.hex_66.hex_75.Thm_Kyprianou_Ch09_McKean_sourceStrictBelowAdmissible
-- name    : Kyprianou.Ch09.McKean.sourceStrictBelowAdmissible
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:19:11.207624+00:00
-- url     : https://prove2.me/theorems/6675f8d8-0309-5e62-a5cf-ed84b7cf111a
-- title:
--   Strict lower barrier passage is admissible in the source Lévy filtration
-- statement:
--   For any translated source Lévy path and any real level, the actual strict lower passage defined as the infimum of positive strict-hit times is a stopping time of its completed right-continuous natural filtration.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Mathlib.Probability.Process.Stopping

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- The actual strict McKean lower-passage rule is admissible for the
completed right-continuous natural filtration, including null bad paths. -/

theorem Kyprianou.Ch09.McKean.sourceStrictBelowAdmissible {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℝ)
    (hX : Kyprianou.Ch09.B1.SourceModel P X F) (x a : ℝ) :
    Kyprianou.Ch09.B1.AdmissibleStop F
      (Kyprianou.Ch09.B1.firstStrictBelow (fun t ω => x + X t ω) a) := by sorry
