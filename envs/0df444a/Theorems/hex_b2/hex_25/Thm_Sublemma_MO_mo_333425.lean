-- Prove2me | Theorems.hex_b2.hex_25.Thm_Sublemma_MO_mo_333425
-- name    : Sublemma.MO.mo_333425
-- status  : Open
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:08.859576+00:00
-- url     : https://prove2.me/theorems/b2251dab-4f16-553c-bafa-08a509f285ae
-- title:
--   A torus flow with a periodic first coordinate
-- statement:
--   On $(\mathbb R/\mathbb Z)^2$, let $F_t(x,y)=(x+t,y+\sqrt2\,t)$. The first coordinate returns after time one, but no point returns to itself at any positive time.
-- source:
--   https://mathoverflow.net/questions/333425

import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.Linarith

set_option autoImplicit false

abbrev AngleCircle := AddCircle (1 : ℝ)

noncomputable def flow (t : ℝ) (p : AngleCircle × AngleCircle) : AngleCircle × AngleCircle :=
  (p.1+(t:AngleCircle), p.2+((Real.sqrt 2*t:ℝ):AngleCircle))

namespace Sublemma.MO
theorem mo_333425 :
    (∀ p : AngleCircle × AngleCircle, (flow 1 p).1 = p.1) ∧
    (∀ (p : AngleCircle × AngleCircle) (t : ℝ), 0 < t → flow t p ≠ p) := by sorry
end Sublemma.MO
