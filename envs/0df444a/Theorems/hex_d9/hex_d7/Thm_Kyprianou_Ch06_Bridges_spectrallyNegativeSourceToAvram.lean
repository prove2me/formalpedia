-- Prove2me | Theorems.hex_d9.hex_d7.Thm_Kyprianou_Ch06_Bridges_spectrallyNegativeSourceToAvram
-- name    : Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:49:27.799643+00:00
-- url     : https://prove2.me/theorems/d9d76e4e-5137-548b-8a78-2483b73eb537
-- title:
--   spectrallyNegativeSourceToAvram
-- statement:
--   Compose the Chapter 6 real-process, triplet, completed-filtration and all-path modification bridges to the Avram interface, preserving the original path almost surely and all three triplet components.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.spectrallyNegativeSourceToAvram
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Ω → ℝ) (b : ℝ) (s2 : NNReal) (nu : Measure ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hT : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b s2 nu)
    (hNeg : nu (Ici 0) = 0) :
    ∃ F : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      ∃ L : AvramDividend.Classical.SpectrallyNegativeLevy P F,
        (∀ᵐ w ∂P, ∀ t, L.X t w = X t w) ∧
        L.c = b ∧ L.σ ^ 2 = (s2 : ℝ) ∧ L.ν = nu := by
  sorry
