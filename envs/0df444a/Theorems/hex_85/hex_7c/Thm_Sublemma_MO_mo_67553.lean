-- Prove2me | Theorems.hex_85.hex_7c.Thm_Sublemma_MO_mo_67553
-- name    : Sublemma.MO.mo_67553
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:05.97629+00:00
-- url     : https://prove2.me/theorems/857c7fe8-6d19-5fdd-b7a5-9515a7a48e7f
-- title:
--   Centering products and computing finite covariance
-- statement:
--   In any commutative ring, $(u-a)(v-b)+a(v-b)+b(u-a)=uv-ab$. For two real lists $f,g$ of the same positive length, prove that the mean of $(f_i-\bar f)(g_i-\bar g)$ is the mean of $f_i g_i$ minus $\bar f\bar g$.
-- source:
--   https://mathoverflow.net/questions/67553

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_67553 :
    (∀ (R : Type) [CommRing R] (fx gx a b : R),
      (fx - a) * (gx - b) + a * (gx - b) + b * (fx - a) = fx * gx - a * b) ∧
    (∀ (n : ℕ), 0 < n → ∀ f g : Fin n → ℝ,
      (∑ i, (f i - (∑ j, f j) / n) * (g i - (∑ j, g j) / n)) / n =
        (∑ i, f i * g i) / n - ((∑ j, f j) / n) * ((∑ j, g j) / n)) := by sorry
end Sublemma.MO
