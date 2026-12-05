-- Prove2me | Theorems.hex_d7.hex_7f.Thm_Kyprianou_Ch07_pureJumpCenteredFiniteReplacementV1
-- name    : Kyprianou.Ch07.pureJumpCenteredFiniteReplacementV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:05:37.623721+00:00
-- url     : https://prove2.me/theorems/d77f4d36-dde3-5823-8448-c52a6d732799
-- title:
--   Centred pure-jump model under first-moment-preserving finite replacement
-- statement:
--   Let X be a centred pure-jump Lévy process whose jumps lie in the closed unit band, and write its Lévy measure as a common core plus a finite measure J. If K is another finite jump measure with the same first moment and the resulting Lévy measure is still supported in the unit band, there is a centred process with Lévy measure core + K. Its small-time marginal expectations for the bounded positive Laplace test differ from those of X by at most R times the time, uniformly in the Laplace parameter, for some finite R. This permits a first-moment-preserving replacement of a positive jump tail when testing upward creeping.

import Mathlib
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem Kyprianou.Ch07.pureJumpCenteredFiniteReplacementV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (b : ℝ)
    (core J K : Measure ℝ)
    (hX : IsRealLevyProcess P X)
    (hT : IsLevyKhintchineTriplet P X b 0 (core + J))
    (hMean : (∫ w, X 1 w ∂P) = 0)
    (hC : IsLevyMeasure core) (hNK : IsLevyMeasure (core + K))
    (hCsup : core (Icc (-1) 1)ᶜ = 0)
    (hJsup : (core + J) (Icc (-1) 1)ᶜ = 0)
    (hKsup : (core + K) (Icc (-1) 1)ᶜ = 0)
    (hJ : J univ < ⊤) (hK : K univ < ⊤)
    (hJi : Integrable (fun z : ℝ => z) J) (hKi : Integrable (fun z : ℝ => z) K)
    (hJK : (∫ z,z ∂J) = (∫ z,z ∂K)) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (Q : Measure Ω') (hQ : IsProbabilityMeasure Q),
        letI : IsProbabilityMeasure Q := hQ
        ∃ (Y : NNReal → Ω' → ℝ) (b' : ℝ) (R : NNReal),
          IsRealLevyProcess Q Y ∧ IsLevyKhintchineTriplet Q Y b' 0 (core + K) ∧
          Integrable (Y 1) Q ∧ (∫ w, Y 1 w ∂Q) = 0 ∧
          ∀ (q t : ℝ), 0 ≤ q → 0 < t →
            |(∫ w, (if 0 < X t.toNNReal w then 1-Real.exp (-q*X t.toNNReal w) else 0) ∂P) -
              (∫ w, (if 0 < Y t.toNNReal w then 1-Real.exp (-q*Y t.toNNReal w) else 0) ∂Q)| ≤ (R:ℝ)*t := by sorry
