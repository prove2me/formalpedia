-- Prove2me | Theorems.hex_a8.hex_84.Thm_PiNormality_PaperInterpolation_separated_weight_interpolation
-- name    : PiNormality.PaperInterpolation.separated_weight_interpolation
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:03:04.533114+00:00
-- url     : https://prove2.me/theorems/a884c220-afb4-5f7e-bf34-89ab6fe17bde
-- title:
--   Interpolation at coordinatewise distinct centers with separated weights
-- statement:
--   Under the volume condition there is a separation constant for the rational weights. For any centers distinct in each coordinate, all sufficiently large heights divisible by the common height multiple admit interpolation of the prescribed jets.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperInterpolation.lean#L121-L165

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Definitions.hex_8f.hex_bf.Def_PiBaseB_Ampleness_AdmissibleBlowupMargin
import Definitions.hex_74.hex_e6.Def_PiBaseB_Ampleness_AdmissibleBlowupPolarization
import Definitions.hex_09.hex_37.Def_PiBaseB_Ampleness_AdmissibleCurveModelDegrees
import Definitions.hex_e9.hex_49.Def_PiBaseB_Ampleness_BlowupCurveMargin
import Definitions.hex_5c.hex_33.Def_PiBaseB_Approximation_AdmissibleMatrixInterpolation
import Definitions.hex_f4.hex_dd.Def_PiBaseB_Geometry_AdmissibleCurveModel
import Definitions.hex_1d.hex_75.Def_PiBaseB_Geometry_AdmissibleCurveWeights
import Definitions.hex_d9.hex_83.Def_PiBaseB_Jets_AdmissibleJetPackets
import Definitions.hex_49.hex_3b.Def_PiBaseB_ResearchPaperInterpolation

open Filter OAI OAI.PiExponent
open scoped BigOperators

namespace PiNormality.PaperInterpolation

noncomputable section

/-- Separated-weight interpolation on the logarithmic curve. The constant and successive
lower thresholds precede the choice of centres. The height step depends only on W and V. -/
theorem separated_weight_interpolation (m K : ℕ) (hm : 1 ≤ m) (_hK : 1 ≤ K)
    (w₀ v₀ θ : ℚ) (hw₀ : 0 < w₀) (hv₀ : 0 < v₀) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hcentres : (K : ℚ) * θ ^ m < 1)
    (hvolume : (K : ℚ) * (w₀ / v₀) * θ ^ m < 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ w : Fin m → ℚ,
      (∀ i, max 1 (D * previousProduct w i) < (w i : ℝ)) →
      let W := Fin.cases w₀ w
      let V := Fin.cases v₀ (fun i => w i / θ)
      0 < heightMultiple W V ∧ ∀ c : Fin K → Fin m → ℂ,
        (∀ i, Function.Injective (fun j => c j i)) →
        ∀ᶠ H : ℕ in atTop, heightMultiple W V ∣ H → Interpolates W V H c := by sorry

end
end PiNormality.PaperInterpolation
