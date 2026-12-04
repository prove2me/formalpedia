-- Prove2me | Theorems.hex_84.hex_11.Thm_OAI_PiExponent_polynomialOfCoefficients_support
-- name    : OAI.PiExponent.polynomialOfCoefficients_support
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:00:23.799821+00:00
-- url     : https://prove2.me/theorems/8411f818-5c97-5b97-8684-4d8631754a5d
-- title:
--   Support of a polynomial reconstructed from labels
-- statement:
--   The support of the reconstructed polynomial is contained in the image of the selected labels under the exponent map.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Polynomials/AuxiliaryPolynomial.lean#L55-L71

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

open scoped BigOperators
open Filter Topology

namespace PiExponent

theorem polynomialOfCoefficients_support {d : ℕ} (S : Finset (Fin d → ℕ))
    (x : S → ℂ) :
    (polynomialOfCoefficients S x).support ⊆ S.image InterpolationMatrix.exponentVector := by sorry

end PiExponent

end OAI
