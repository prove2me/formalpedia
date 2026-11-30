-- Prove2me | Theorems.hex_96.hex_fb.Thm_LL_Decomp587f_r3Nine_sub2
-- name    : LL_Decomp587f.r3Nine_sub2
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-11-19T08:19:37.079996+00:00
-- url     : https://prove2.me/theorems/96fb8cad-6eee-460f-b87a-95a8a5e68d80
-- title:
--   Buchstab Row 4 simplex bound on $[\frac{1307}{640}, \frac{329}{160}]$
-- statement:
--   Subinterval restriction of `LL_Decomp587f.r3Nine_short` to $\varphi \in [\frac{1307}{640}, \frac{329}{160}]$.
--
--   For any Buchstab function $\omega : \mathbb{R} \to \mathbb{R}$ vanishing below $1$ (`IsBuchstab` and `ZeroBelowOne`) and every $\varphi \in [\frac{1307}{640}, \frac{329}{160}]$,
--
--   $$
--   \int_{25/89}^{2/5} \int_{x_0}^{2/5} \int_{x_1}^{2/5} \frac{\omega\!\left(\frac{\varphi - x_0 - x_1 - x_2}{x_1}\right)}{x_0 x_1^2 x_2}\, dx_2\, dx_1\, dx_0 \le \frac{12408337}{1000000000}.
--   $$
-- source:
--   Wu Buchstab Row 4 (`LL_Decomp587f.r3Nine_short`) subinterval decomposition over φ ∈ [2, 13/5]

import Mathlib
import Definitions.hex_50.hex_69.Def_LL_Decomp587f_IsBuchstab
import Definitions.hex_17.hex_0f.Def_LL_Decomp587f_ZeroBelowOne
import Definitions.hex_bd.hex_43.Def_LL_Decomp587f_buchstabIntegral

open Real Set MeasureTheory

namespace LL_Decomp587f
theorem r3Nine_sub2 {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (1307 / 640 : ℝ) ≤ φ) (hφtop : φ ≤ (329 / 160 : ℝ)) :
    buchstabIntegral ω 1 (fun _ => (25 / 89 : ℝ)) (fun _ => (2 / 5 : ℝ)) φ ≤ (12408337 / 1000000000 : ℝ) := by sorry
end LL_Decomp587f
