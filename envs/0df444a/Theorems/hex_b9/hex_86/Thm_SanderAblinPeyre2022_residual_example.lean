-- Prove2me | Theorems.hex_b9.hex_86.Thm_SanderAblinPeyre2022_residual_example
-- name    : SanderAblinPeyre2022.residual_example
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:30:59.400537+00:00
-- url     : https://prove2.me/theorems/b98636ed-1fe3-55eb-b445-369e9c9e7ba4
-- title:
--   Negative example: residual interpolation
-- statement:
--   For residuals $f(x,\theta_n)=n$ interpolated by $\varphi(x,s)=Ns$: $\varphi(\cdot,n/N)=n$, $x(s)=x_0+Ns^2/2$ solves eq. (2), $x_N=x_0+(N-1)/2$, and $x(1)-x_N=1/2$.
-- source:
--   M. E. Sander, P. Ablin, G. Peyre, Do Residual Neural Networks discretize Neural Ordinary Differential Equations?, NeurIPS 2022, arXiv:2205.14612v2, Section 3.1, p. 4

import Definitions.hex_a9.hex_0e.Def_SanderAblinPeyre2022_Defs
import Mathlib

namespace SanderAblinPeyre2022
open Set
theorem residual_example (x0 : ℝ) {N : ℕ} (hN : 0 < N) :
    (∀ n : ℕ, (N : ℝ) * ((n : ℝ) / N) = n) ∧
    (∀ s : ℝ, HasDerivAt (fun s : ℝ => x0 + N * s ^ 2 / 2) (N * s) s) ∧
    euler (fun _ s => (N : ℝ) * s) x0 N N = x0 + ((N : ℝ) - 1) / 2 ∧
    (x0 + (N : ℝ) / 2) - euler (fun _ s => (N : ℝ) * s) x0 N N = 1 / 2 := by sorry
end SanderAblinPeyre2022
