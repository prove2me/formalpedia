-- Prove2me | Theorems.hex_76.hex_2e.Thm_LL_AvgWaveCoeff1128_leaf_s5_07c_coeff
-- name    : LL_AvgWaveCoeff1128.leaf_s5_07c_coeff
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-11-28T15:45:31.659053+00:00
-- url     : https://prove2.me/theorems/762e93ce-191b-415f-a382-7df230f5905e
-- title:
--   The Fourier coefficients of the averaged square wave are $c_\Delta(h)$
-- statement:
--   For real $0<\Delta\le1/4$ and every integer $h$, $\frac12\int_0^2 e(-hy/2)\,A_\Delta(y)\,dy=c_\Delta(h)$, where $A_\Delta(y)=\frac1{2\Delta}\int_{y-\Delta}^{y+\Delta}(-1)^{\lfloor t\rfloor}dt$, $e(x)=\exp(2\pi ix)$, and $c_\Delta(h)=-\frac{2i}{\pi h}\frac{\sin(\pi h\Delta)}{\pi h\Delta}$ for odd $h$ and $0$ for even $h$.
-- source:
--   J. Brüdern and A. Perelli, Exponential sums and additive problems involving square-free numbers, 1998, Section 7, page 370, display (40).

import Mathlib
import Definitions.hex_17.hex_3d.Def_LL_AvgWaveCoeff1128_s5SqCoeff
import Definitions.hex_cb.hex_b7.Def_LL_AvgWaveCoeff1128_s5AvgWave
import Definitions.hex_aa.hex_4e.Def_LL_AvgWaveCoeff1128_eC

namespace LL_AvgWaveCoeff1128
theorem leaf_s5_07c_coeff (Δ : ℝ) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 1 / 4) (h : ℤ) :
    (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..2, eC (-(h / 2 * y)) * s5AvgWave Δ y = s5SqCoeff Δ h := by sorry
end LL_AvgWaveCoeff1128
