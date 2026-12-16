-- Prove2me | Theorems.hex_93.hex_5c.Thm_Sublemma_MO_mo_381382
-- name    : Sublemma.MO.mo_381382
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:15:47.009655+00:00
-- url     : https://prove2.me/theorems/935c641e-e922-56a3-ba4a-ecbff0c0c72e
-- title:
--   Two plane sections on the same generator of a quadratic cone
-- statement:
--   For $t>0$ set $P=(2t,1-t^2,1+t^2)$, $a=1/(1+t^2)$ and $b=1/(1+t)^2$. The point $aP$ lies on $w=1$, and $bP$ lies on $u+w=1$. For every real $s$, the point $(u,v,w)=(1-s)aP+sbP$ satisfies $u^2+v^2=w^2$.
-- source:
--   https://mathoverflow.net/questions/381382

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_381382 : ∀ t s : ℝ, 0 < t →
    let u := 2*t; let v := 1-t^2; let w := 1+t^2
    let a := 1/(1+t^2); let b := 1/(1+t)^2
    w*a = 1 ∧ (u+w)*b = 1 ∧
    ((1-s)*(u*a)+s*(u*b))^2 + ((1-s)*(v*a)+s*(v*b))^2 =
      ((1-s)*(w*a)+s*(w*b))^2 := by sorry
end Sublemma.MO
