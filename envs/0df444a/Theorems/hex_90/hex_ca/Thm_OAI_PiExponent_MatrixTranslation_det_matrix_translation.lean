-- Prove2me | Theorems.hex_90.hex_ca.Thm_OAI_PiExponent_MatrixTranslation_det_matrix_translation
-- name    : OAI.PiExponent.MatrixTranslation.det_matrix_translation
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T10:56:58.896714+00:00
-- url     : https://prove2.me/theorems/90cad793-f1e1-5c5a-a36a-c31416d9770c
-- title:
--   Row expansion of a determinant after translation
-- statement:
--   Multilinearity expands the translated determinant into a finite sum indexed by choices for each row. Each summand is a scalar times a determinant of coefficients of the period monomials.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/OAI/NumberTheory/PiExponent/Approximation/MatrixTranslation.lean#L214-L237

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation

namespace OAI

namespace PiExponent.MatrixTranslation

open scoped BigOperators
open MvPolynomial
open RowTranslation

theorem det_matrix_translation {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ℕ} (r : Fin m → ℂ) (T : Fin m → ℕ)
    (j s : ι → ℕ) (ω : ℂ) (b : ι → Fin m → ℕ)
    (h : ι → ℕ) (a : ι → Fin m → ℕ) (S : Finset (Fin m →₀ ℕ))
    (hp : ∀ i c, (periodMonomial (j i) ω (h c) (a c)).support ⊆ S) :
    Matrix.det (fun i c => InterpolationMatrix.entry r
      (fun k => InterpolationMatrix.truncatedLog (T k)) (j i) (s i) (b i) (h c) (a c)) =
      ∑ f : (∀ i, RowChoices S (InterpolationMatrix.exponentVector (b i)) (s i)),
        (∏ i, rowScalar (fun k => (j i : ℂ) * (r k - ω))
          (fun k => tail (T k) (PowerSeries.log ℂ))
          (InterpolationMatrix.exponentVector (b i)) (f i).1.1 (f i).2.1 (f i).2.2) *
          Matrix.det (fun i c => PowerSeries.coeff (s i - (f i).2.2)
            ((periodMonomial (j i) ω (h c) (a c)).coeff (f i).1.1)) := by sorry

end PiExponent.MatrixTranslation

end OAI
