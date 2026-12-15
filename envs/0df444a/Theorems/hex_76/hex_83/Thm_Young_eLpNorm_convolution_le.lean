-- Prove2me | Theorems.hex_76.hex_83.Thm_Young_eLpNorm_convolution_le
-- name    : Young.eLpNorm_convolution_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:35:08.76339+00:00
-- url     : https://prove2.me/theorems/7683f086-e00f-5e8f-9a98-8be0e7cbd001
-- title:
--   Young's convolution inequality for scalar functions
-- statement:
--   **Young's convolution inequality** for scalar-valued functions on a locally compact, second countable group with a (right-invariant) Haar measure: if $1 \le  p, q, r$ and $1/p + 1/q = 1/r + 1$, then $\|f \star  g\|_r \le  \|f\|_p \|g\|_q$.
--
--   **Role.** Young's convolution inequality in the form used in the ErdosMath repository. The proof is the Carleson project's (https://github.com/fpvandoorn/carleson, Apache 2.0); this file restates it for scalar-valued functions and derives the discrete case.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Convolution.lean#L23-L32

import Definitions.hex_39.hex_02.Def_Young_Carleson_Data_ENNReal
import Definitions.hex_01.hex_e8.Def_Young_Carleson_ENorm
import Definitions.hex_bd.hex_83.Def_Young_Carleson_MeasureTheory_Integral_Periodic
import Definitions.hex_f0.hex_9d.Def_Young_Carleson_MeasureTheory_Measure_Haar_Unique
import Definitions.hex_e8.hex_98.Def_Young_Carleson_Misc
import Definitions.hex_ad.hex_fe.Def_Young_Convolution
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Analysis.Fourier.AddCircle

open MeasureTheory ENNReal
open scoped Convolution
open Young
variable {𝕜 : Type*} [RCLike 𝕜]
  {G : Type*} [MeasurableSpace G] [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [μ.IsAddRightInvariant]

theorem Young.eLpNorm_convolution_le {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) {f g : G → 𝕜} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f ⋆[ContinuousLinearMap.mul 𝕜 𝕜, μ] g) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by sorry
