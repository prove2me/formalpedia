-- Prove2me | Theorems.hex_78.hex_48.Thm_Kyprianou_Ch06_WorkerC_transportLocalTimeRegeneration
-- name    : Kyprianou.Ch06.WorkerC.transportLocalTimeRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:23:50.1055+00:00
-- url     : https://prove2.me/theorems/7848612a-f83e-59bc-96d4-e6adb35f83ac
-- title:
--   Local time regeneration under measurable transformations of triples
-- statement:
--   If a measurable transformation carries the original local-time triple and every restarted contact triple to those of a second clock almost surely, regeneration of the first clock implies regeneration of the second in the same filtration.
-- source:
--   Kyprianou Chapter 6, local time regeneration

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

/-- Regeneration is preserved by a measurable path transformation
that agrees almost surely with the original and restarted triples. -/

theorem Kyprianou.Ch06.WorkerC.transportLocalTimeRegeneration {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L A : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (G : (NNReal → Real × Real × NNReal) → (NNReal → Real × Real × NNReal))
    (hG : Measurable G)
    (hOrig : ∀ᵐ w ∂P, G (OriginalLocalTimeTriple X L w) =
      OriginalLocalTimeTriple X A w)
    (hShift : ∀ T : Omega → WithTop NNReal, IsStopTime F T →
      P {w | T w ≠ ⊤ ∧ X ((T w).untopD 0) w ≠
        runningMaximum X ((T w).untopD 0) w} = 0 →
      ∀ᵐ w ∂P, T w ≠ ⊤ → G (ShiftedLocalTimeTriple X L T w) =
        ShiftedLocalTimeTriple X A T w) :
    LocalTimeRegeneration P F X A := by
  sorry
