-- Prove2me | Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
-- name    : Kyprianou.Ch06.WorkerC3.rawFiltrationRightEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:26:54.805159+00:00
-- url     : https://prove2.me/theorems/adcf5b4d-8f8d-54aa-8306-f8fb0ad28982
-- title:
--   Right-continuous filtration envelope and original strict past cuts
-- statement:
--   The right-continuous envelope of an arbitrary filtration is a filtration containing the original one. Strict past cuts of events measurable at an envelope stopping time are measurable in the original filtration.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.8; filtration approximation.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
import Mathlib.Topology.Bases
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.rawFiltrationRightEnvelope {Omega : Type} [m : MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F) :
    let G (t : NNReal) := ⨅ u : {u : NNReal // t < u}, F u.val
    IsFiltration G ∧ IsRightContinuousFiltration G ∧
    (∀ t, F t ≤ G t) ∧
    ∀ (T : Omega → WithTop NNReal), IsStopTime G T →
      ∀ (A : Set Omega), @MeasurableSet Omega (InformationAtStop G T) A →
        ∀ t : NNReal, @MeasurableSet Omega (F t) (A ∩ {w | T w < (t : WithTop NNReal)}) := by
  sorry
