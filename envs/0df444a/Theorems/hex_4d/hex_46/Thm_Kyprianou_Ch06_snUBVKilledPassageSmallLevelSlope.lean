-- Prove2me | Theorems.hex_4d.hex_46.Thm_Kyprianou_Ch06_snUBVKilledPassageSmallLevelSlope
-- name    : Kyprianou.Ch06.snUBVKilledPassageSmallLevelSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T23:16:44.353015+00:00
-- url     : https://prove2.me/theorems/4d46ffc4-e967-53f5-bfb0-4e2027d1f6e3
-- title:
--   Killed ascending passage: survival near zero and driftless small-level slope
-- statement:
--   The actual killed ascending first-passage path survives on some positive interval and has zero right derivative in the level parameter when the ladder time drift is zero. This is the inverse-clock probabilistic core; upper slope and regularity follow deterministically from it.
-- source:
--   Kyprianou (2006), Exercise 6.2(ii), printed p.175; solution p.330.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snUBVKilledPassageSmallLevelSlope
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (psi : NNReal → Real) (Phi : NNReal → NNReal)
    (kill drift : NNReal) (ladderJump : Measure NNReal)
    (hX : IsRealLevyProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 nu)
    (hNoPositiveJumps : nu (Set.Ioi 0) = 0)
    (hUnboundedVariation : ¬ (sigma2 = 0 ∧
      (∫⁻ y in {y : Real | |y| < 1},
        ENNReal.ofReal |y| ∂nu) < ⊤))
    (hLaplace : ∀ (t lambda : NNReal),
      (∫ omega,
        Real.exp ((lambda : Real) * X t omega) ∂P) =
          Real.exp ((t : Real) * psi lambda))
    (hRightInverse : ∀ a : NNReal,
      psi (Phi a) = (a : Real))
    (hLadderMeasure : ladderJump {0} = 0 ∧
      (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real))
        ∂ladderJump) < ⊤)
    (hLadderExponent : ∀ a : NNReal,
      (Phi a : Real) = (kill : Real) +
        (drift : Real) * (a : Real) +
        (∫⁻ y : NNReal,
          ENNReal.ofReal
            (1 - Real.exp (-(a : Real) * (y : Real)))
          ∂ladderJump).toReal)
    (hPassageTransform : ∀ (a x : NNReal),
      (∫ omega,
        if firstEntranceTime X 0 (Set.Ioi (x : Real)) omega = ⊤
        then (0 : Real)
        else Real.exp (-(a : Real) *
          (↑((firstEntranceTime X 0
             (Set.Ioi (x : Real)) omega).untopD 0) : Real)) ∂P) =
        Real.exp (-(x : Real) * (Phi a : Real)))
    (hDriftZero : drift = 0) :
    (∀ᵐ omega ∂P, ∃ delta : NNReal, 0 < delta ∧
      ∀ x : NNReal, 0 < x → x < delta →
        firstEntranceTime X 0 (Set.Ioi (x : Real)) omega ≠ ⊤) ∧
    (∀ᵐ omega ∂P,
      Tendsto (fun x : NNReal =>
        (firstEntranceTime X 0 (Set.Ioi (x : Real))
          omega).untopD 0 / x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) := by
  sorry
end Kyprianou.Ch06
