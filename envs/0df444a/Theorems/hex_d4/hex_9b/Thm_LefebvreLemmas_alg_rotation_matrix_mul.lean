-- Prove2me | Theorems.hex_d4.hex_9b.Thm_LefebvreLemmas_alg_rotation_matrix_mul
-- name    : LefebvreLemmas.alg_rotation_matrix_mul
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:28.840753+00:00
-- url     : https://prove2.me/theorems/d49b2f8f-5221-592e-8804-a4a1a5967928
-- title:
--   Rotation matrix mul
-- statement:
--   Plane rotation matrices compose by adding angles: $R(a)R(b) = R(a+b)$, where
--   $R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (addition formulas for sine and cosine in matrix form).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_rotation_matrix_mul (a b : ℝ) :
    !![Real.cos a, -Real.sin a; Real.sin a, Real.cos a] *
        !![Real.cos b, -Real.sin b; Real.sin b, Real.cos b]
      = !![Real.cos (a + b), -Real.sin (a + b); Real.sin (a + b), Real.cos (a + b)] := by sorry
end LefebvreLemmas
