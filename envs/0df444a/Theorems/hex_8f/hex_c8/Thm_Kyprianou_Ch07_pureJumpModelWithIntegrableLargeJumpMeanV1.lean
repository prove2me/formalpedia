-- Prove2me | Theorems.hex_8f.hex_c8.Thm_Kyprianou_Ch07_pureJumpModelWithIntegrableLargeJumpMeanV1
-- name    : Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T14:33:15.651886+00:00
-- url     : https://prove2.me/theorems/8fc88dd9-b93b-5044-809a-c37aa2cee8b2
-- title:
--   Pure-jump Lévy model with integrable large-jump mean
-- statement:
--   Given a real drift and a Lévy measure whose large jumps have finite absolute first moment, there exists a pure-jump real Lévy process with that triplet. Its unit increment is integrable and has mean equal to the drift plus the integral of the uncompensated large jumps.

import Mathlib
import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Theorems.hex_46.hex_db.Thm_Kyprianou_Ch02_prmFiniteCompensatedStronglyAdaptedIntegrableV1
import Theorems.hex_e5.hex_40.Thm_Kyprianou_Ch02_prmFiniteCompensatedConditionalExpectationV1
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand
import Theorems.hex_57.hex_9b.Thm_Kyprianou_Ch01_levyTripletExponentSignBridge
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory ProbabilityTheory Set Filter Kyprianou Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.pureJumpModelWithIntegrableLargeJumpMeanV1 (b : ℝ) (Pi : Measure ℝ)
    (hPi : ProbabilityTheory.IsLevyMeasure Pi)
    (hfirst : IntegrableOn (fun x : ℝ => x) {x : ℝ | 1 ≤ |x|} Pi) :
    ∃ (Omega : Type) (m : MeasurableSpace Omega),
      letI : MeasurableSpace Omega := m
      ∃ (P : Measure Omega) (hP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := hP
        ∃ X : NNReal → Omega → ℝ,
          IsRealLevyProcess P X ∧ IsLevyKhintchineTriplet P X b 0 Pi ∧
          Integrable (X 1) P ∧
          (∫ w, X 1 w ∂P) = b + ∫ x in {x : ℝ | 1 ≤ |x|}, x ∂Pi := by sorry
