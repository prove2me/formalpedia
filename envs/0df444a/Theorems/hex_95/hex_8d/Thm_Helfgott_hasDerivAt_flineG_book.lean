-- Prove2me | Theorems.hex_95.hex_8d.Thm_Helfgott_hasDerivAt_flineG_book
-- name    : Helfgott.hasDerivAt_flineG_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T11:14:04.930268+00:00
-- url     : https://prove2.me/theorems/958d2802-b941-5a31-a08f-6de56f44d992
-- title:
--   Differentiability of the critical-line Mellin transform
-- statement:
--   Under the Plancherel data $\mathrm{PlancherelData}(\varphi,C,c)$, the Mellin transform $F(t)=\mathcal F\Phi(t/2\pi)$ on $\Re s=1/2$ is differentiable with derivative $F'(t)=(2\pi)^{-1}\mathcal F(\Phi_D)(t/2\pi)$, where $\Phi_D(x)=-2\pi ix\,\Phi(x)$. This follows from differentiating the Fourier integral, whose kernel derivative produces exactly $\Phi_D$.
-- source:
--   TernaryGoldbach.Explicit.MellinPlancherelGen.hasDerivAt_flineG

import Mathlib
import Definitions.hex_79.hex_84.Def_Helfgott_PhiG
import Definitions.hex_94.hex_32.Def_Helfgott_Flines
open Complex MeasureTheory Set Filter FourierTransform
open scoped Real ContDiff SchwartzMap

namespace Helfgott

theorem hasDerivAt_flineG_book {φ : ℝ → ℂ} {C c : ℝ} (hp : PlancherelData φ C c) (t : ℝ) :
    HasDerivAt (flineG φ) (flineDG φ t) t := by sorry

end Helfgott
