-- Prove2me | Theorems.hex_a7.hex_8b.Thm_Kyprianou_Ch06_WorkerC_localTimeRegenerationFromContactApproximation
-- name    : Kyprianou.Ch06.WorkerC.localTimeRegenerationFromContactApproximation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:30:28.508941+00:00
-- url     : https://prove2.me/theorems/a78bc7de-1aac-50f7-8955-3bc202a72883
-- title:
--   Local time regeneration passes through contact stopping approximations
-- statement:
--   Local time regeneration at genuine contact stopping times passes to a limiting contact observation under eventually matching event indicators and almost sure coordinate convergence of measurable versions of the triples. The limiting observation need not itself be a raw stopping time.
-- source:
--   Auxiliary result for local time regeneration in Kyprianou (2006), Chapter 6

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_c6.hex_24.Thm_Kyprianou_Ch06_WorkerC_restrictedPathLawLimitUnderContactApproximation
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Regeneration at genuine contact stops passes to a limiting contact
observation, without requiring the limiting time to be a raw stopping time.
Measurable path versions suffice, so ambient completeness is unnecessary. -/

theorem Kyprianou.Ch06.WorkerC.localTimeRegenerationFromContactApproximation {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal)
    (hReg : LocalTimeRegeneration P F X L)
    (R : Nat → Omega → WithTop NNReal)
    (hR : ∀ n, IsStopTime F (R n))
    (hContact : ∀ n, P {w | R n w ≠ ⊤ ∧ X ((R n w).untopD 0) w ≠
      runningMaximum X ((R n w).untopD 0) w} = 0)
    (D : Nat → Set Omega) (A : Set Omega)
    (hD : ∀ n, MeasurableSet (D n))
    (hDstop : ∀ n, @MeasurableSet Omega (InformationAtStop F (R n)) (D n))
    (hDfin : ∀ n w, w ∈ D n → R n w ≠ ⊤)
    (hA : MeasurableSet A)
    (T : Omega → WithTop NNReal)
    (Y : Nat → Omega → NNReal → Real × Real × NNReal)
    (V Z : Omega → NNReal → Real × Real × NNReal)
    (hY : ∀ n u, Measurable (fun w => Y n w u))
    (hV : ∀ u, Measurable (fun w => V w u))
    (hZ : ∀ u, Measurable (fun w => Z w u))
    (hYE : ∀ n, ∀ᵐ w ∂P, w ∈ D n → Y n w = ShiftedLocalTimeTriple X L (R n) w)
    (hVE : ∀ᵐ w ∂P, w ∈ A → V w = ShiftedLocalTimeTriple X L T w)
    (hZE : ∀ᵐ w ∂P, Z w = OriginalLocalTimeTriple X L w)
    (hEvents : ∀ᵐ w ∂P, ∀ᶠ n in atTop, w ∈ D n ↔ w ∈ A)
    (hLimit : ∀ᵐ w ∂P, w ∈ A → ∀ u,
      Tendsto (fun n => Y n w u) atTop (nhds (V w u))) :
    ∀ B : Set (NNReal → Real × Real × NNReal), MeasurableSet B →
      P {w | w ∈ A ∧ ShiftedLocalTimeTriple X L T w ∈ B} =
        P A * P {w | OriginalLocalTimeTriple X L w ∈ B} := by
  sorry
