-- Prove2me | Theorems.hex_8d.hex_43.Thm_OAI_PiExponent_WeightedHomogeneousSubstitution_supportBound_substitution
-- name    : OAI.PiExponent.WeightedHomogeneousSubstitution.supportBound_substitution
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:17.876439+00:00
-- url     : https://prove2.me/theorems/8d43e0ec-ac8a-53ff-95b1-ab72b6873ca9
-- title:
--   Weighted support after monomial substitution
-- statement:
--   A uniform weight bound for the substituted monomials gives a weighted support bound for the resulting polynomial in terms of the source degree.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/WeightedHomogeneousSubstitution.lean#L18-L33

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry

/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

namespace PiExponent.WeightedHomogeneousSubstitution
noncomputable section
open scoped BigOperators
open MvPolynomial
open WeightedSliceDegree
open PiExponentSeshadri.Projective

variable {σ ι K : Type*}

theorem supportBound_substitution [Field K] (ρ : ι → ℝ) (B : ℝ)
    (a : σ → ι →₀ ℕ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B)
    (n : ℕ) (p : MvPolynomial.homogeneousSubmodule σ K n) :
    SupportBound ρ ((n : ℝ) * B)
      (MvPolynomial.aeval (fun j => MvPolynomial.monomial (a j) (1 : K)) p.val) := by sorry

end
end PiExponent.WeightedHomogeneousSubstitution

end OAI
