-- Prove2me | Theorems.hex_d1.hex_62.Thm_Kyprianou_Ch06_snUBVLadderDriftAndActivity
-- name    : Kyprianou.Ch06.snUBVLadderDriftAndActivity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:34:25.170301+00:00
-- url     : https://prove2.me/theorems/d162af01-f59b-5d94-9540-2623ce8eea87
-- title:
--   Unbounded-variation inverse exponent: zero ladder drift and infinite jump activity
-- statement:
--   Unbounded-variation inverse exponent: zero ladder drift and infinite jump activity
-- source:
--   Kyprianou (2006), Exercise 6.2(i)–(iii), printed p. 175; physical PDF p. 93.; exact component of Kyprianou.Ch06.spectrallyNegativeUnboundedVariationFirstPassageV2

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem snUBVLadderDriftAndActivity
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
          ∂ladderJump).toReal) :
    (drift = 0) ∧ ladderJump (Set.Ioi 0) = ⊤ := by
  sorry

end Kyprianou.Ch06
