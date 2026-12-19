-- Prove2me | Theorems.hex_68.hex_e5.Thm_EuclideanPrices_triangle_mean_width
-- name    : EuclideanPrices.triangle_mean_width
-- status  : Disproved
-- author  : @LG
-- created : 2026-12-15T18:46:45.662106+00:00
-- url     : https://prove2.me/theorems/68e5e1c5-2a2a-51f6-84df-fbbb76fc8af2
-- title:
--   Geometry — a triangle's mean width is half its perimeter
-- statement:
--   For three sites forming a triangle, the mean width W({a,b,c}) equals half the perimeter (‖a-b‖+‖b-c‖+‖c-a‖)/2. The planar polygon case of the shared-label formula (a triangle costs half its perimeter per bit).
-- source:
--   https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf

import Mathlib
import Definitions.hex_da.hex_0f.Def_EuclideanPrices_Setup
import Definitions.hex_ef.hex_49.Def_EuclideanPrices_SpectralFlat

namespace EuclideanPrices

attribute [instance] Setup.instField Setup.instNormed Setup.instInner Setup.instDecEq

theorem triangle_mean_width (S : Setup) (a b c : S.K) :
    S.W {a, b, c} = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2 := by sorry

end EuclideanPrices
