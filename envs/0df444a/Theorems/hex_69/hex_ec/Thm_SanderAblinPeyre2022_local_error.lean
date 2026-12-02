-- Prove2me | Theorems.hex_69.hex_ec.Thm_SanderAblinPeyre2022_local_error
-- name    : SanderAblinPeyre2022.local_error
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:29:53.75715+00:00
-- url     : https://prove2.me/theorems/69ec951e-0b28-5e36-9ce4-631b7abfc0fa
-- title:
--   Taylor local error of one Euler step
-- statement:
--   In a real normed space, if $x$ has derivative $\dot x$ and $\dot x$ has derivative $\ddot x$ on $[s,s+h]$ (within the interval), $h\ge0$, and $\|\ddot x\|\le K$ there, then $\|x(s+h)-x(s)-h\dot x(s)\|\le Kh^2/2$.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Appendix A.1, Taylor step

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem local_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x x' x'' : ℝ → E} {s h K : ℝ} (hh : 0 ≤ h)
    (hx : ∀ t ∈ Icc s (s + h), HasDerivWithinAt x (x' t) (Icc s (s + h)) t)
    (hx' : ∀ t ∈ Icc s (s + h), HasDerivWithinAt x' (x'' t) (Icc s (s + h)) t)
    (hK : ∀ t ∈ Icc s (s + h), ‖x'' t‖ ≤ K) :
    ‖x (s + h) - x s - h • x' s‖ ≤ K * h ^ 2 / 2 := by sorry
end SanderAblinPeyre2022
