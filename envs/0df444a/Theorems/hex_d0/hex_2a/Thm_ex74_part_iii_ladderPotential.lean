-- Prove2me | Theorems.hex_d0.hex_2a.Thm_ex74_part_iii_ladderPotential
-- name    : ex74_part_iii_ladderPotential
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:43:25.009605+00:00
-- url     : https://prove2.me/theorems/d02a9e35-d249-5895-a2e2-d845b5395115
-- title:
--   ex74_part_iii_ladderPotential
-- statement:
--   Automatically extracted helper theorem ex74_part_iii_ladderPotential from oversized parent candidate ab869b79df81b10cbef9ebe8405ec9f35014216fd5a10aacaad640098e5d655a.
-- source:
--   candidate-decomposition:65e5de7f-38b3-4164-91b1-62910b2e723b:ab869b79df81b10cbef9ebe8405ec9f35014216fd5a10aacaad640098e5d655a

import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch07

theorem ex74_part_iii_ladderPotential
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Omega → Real)
    (F : NNReal → MeasurableSpace Omega)
    (Lup : NNReal → Omega → NNReal)
    (Pi U : Measure Real)
    (b : Real) (sigma2 : NNReal)
    (alpha rho : Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hLeft : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (hAlpha : 0 < alpha ∧ alpha < 2)
    (hRho : 0 < rho ∧ rho < 1)
    (hNoSubordinator : (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => X t omega)) ∧
      (¬ ∀ᵐ omega ∂P,
          Monotone (fun t : NNReal => -X t omega)))
    (hPositiveJumps : 0 < Pi (Set.Ioi 0))
    (hStableScaling : ∀ t : NNReal, 0 < t ->
       ∀ B : Set Real, MeasurableSet B ->
         P {omega | X t omega ∈ B} =
           P {omega | ((t : Real) ^ (1 / alpha)) * X 1 omega ∈ B})
    (hPositivity : ∀ t : NNReal, 0 < t ->
       P {omega | 0 ≤ X t omega} = ENNReal.ofReal rho)
    (hLocalUp : Kyprianou.Ch06.IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hAscendingPotential : ∀ B : Set Real, MeasurableSet B ->
       U B = ∫⁻ s : Real in Set.Ici 0,
         P {omega | let tau :=
           Kyprianou.Ch06.inverseLocalTime Lup (Real.toNNReal s) omega
           tau ≠ ⊤ ∧
           Kyprianou.Ch06.runningMaximum X (tau.untopD 0) omega ∈ B}
         ∂volume) :
    (∃ cPotential : Real, 0 < cPotential ∧
       ∀ B : Set Real, MeasurableSet B ->
         U B = ∫⁻ h : Real in (B ∩ Set.Ioi 0),
           ENNReal.ofReal
             (cPotential * (h ^ (alpha * rho - 1)) /
               Real.Gamma (alpha * rho)) ∂volume) := by sorry
