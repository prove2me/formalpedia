-- Prove2me | Theorems.hex_9c.hex_c7.Thm_Kyprianou_Ch06_Bridges_spectralRepresentativePreservesDrift
-- name    : Kyprianou.Ch06.Bridges.spectralRepresentativePreservesDrift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:49:30.722211+00:00
-- url     : https://prove2.me/theorems/9cc7be67-44d8-568e-a16d-18ec8a3405cd
-- title:
--   spectralRepresentativePreservesDrift
-- statement:
--   Strengthen the verified spectrally negative modification proof by recording the exact truncated drift coefficient as well as the Gaussian variance and jump measure.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.spectralRepresentativePreservesDrift
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → ℝ)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNatural : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (T : ProbabilityTheory.LevyKhintchineTriple)
    (hLK : ∀ (t : NNReal) (xi : ℝ),
      charFun (P.map (X t)) xi =
        Complex.exp (((t : ℝ) : ℂ) *
          Kyprianou.Ch01.levyTripleExponent T xi))
    (hNegative : T.levyMeasure (Set.Ici (0 : ℝ)) = 0) :
    ∃ (Y : NNReal → Omega → ℝ)
      (L : AvramDividend.Classical.SpectrallyNegativeLevy P F),
      (∀ᵐ omega ∂P, ∀ t : NNReal, Y t omega = X t omega) ∧
      L.X = Y ∧ L.ν = T.levyMeasure ∧
      L.σ ^ 2 = (T.gaussianVariance : ℝ) ∧ L.c = T.drift := by
  sorry
