-- Prove2me | Theorems.hex_c0.hex_89.Thm_Kyprianou_Ch06_WorkerA_closedOpenRegularityZeroDriftInfinite
-- name    : Kyprianou.Ch06.WorkerA.closedOpenRegularityZeroDriftInfinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:33:46.499125+00:00
-- url     : https://prove2.me/theorems/c0898332-9c21-5c4d-8443-864fd734328c
-- title:
--   Closed and open regularity agree in zero-drift infinite-activity BV case
-- statement:
--   The positive closed and open half-line entrance times have equal regularity for a bounded-variation Levy process with zero physical drift and infinite Levy measure.
-- source:
--   Kyprianou (2006), Corollary 6.6, p. 144; Chapter 5 Exercise 5.9 polarity

import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_86.hex_3c.Thm_Kyprianou_Ch06_Bridges_genericZeroNormalisation
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_0d.hex_88.Thm_Kyprianou_Ch05_exercise59ZeroDriftPolarPoints
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.closedOpenRegularityZeroDriftInfinite {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : ℝ) (sigma2 : NNReal) (nu : Measure ℝ)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧
      (∫⁻ z in Set.Ioo (-1 : ℝ) 1, ENNReal.ofReal |z| ∂nu) < ⊤)
    (hDrift : b - (∫ z in Set.Ioo (-1 : ℝ) 1, z ∂nu) = 0)
    (hInf : nu Set.univ = ⊤) :
    Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ici 0) ↔
      Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) := by
  sorry
