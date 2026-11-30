-- Prove2me | Theorems.hex_cd.hex_bd.Thm_BianchiIX_entrance_denom_bounds
-- name    : BianchiIX.entrance_denom_bounds
-- status  : Proved
-- author  : @trppppp
-- created : 2026-11-05T07:44:42.153506+00:00
-- url     : https://prove2.me/theorems/cdbdc53a-9cdc-460f-a903-c8987ec54b7a
-- title:
--   The entrance projection denominator is positive and quadratically bounded
-- statement:
--   For $y=(m,u,v,w)\in\mathbb R^4$, define
--   $$K(u,v,w)=u^2+v^2+w^2-2(uv+vw+wu),\qquad \kappa=u(v+w-u),$$
--   $$F_m=-v^2+w^2+u(v-w)-m\kappa,\qquad
--   F_u=\tfrac12(1-m^2-(v-w)^2+u^2)u,$$
--   $$F_v=(m-1-\kappa)v,\qquad F_w=(-m-1-\kappa)w,\qquad
--   F=(F_m,F_u,F_v,F_w),$$
--   and $E(m,v)=(m-1)^2+v^2$.
--
--   Put $c=u(v+w-u)$, $s(m,u,v,w)=m-1-c$,
--   $b(m,u,v,w)=(1-m^2-(v-w)^2+u^2)/2$,
--   $D(m,u,v,w)=3+m^2+K(u,v,w)$, and $r(m,v)=\sqrt{(m-1)^2+v^2}$.
--
--   Assume $k\geq7/4$, $4k/5\leq m-1\leq101k/100$,
--   $0\leq u,w\leq1/10000$, and $0\leq v\leq1$.
--   Then $0<D(m,u,v,w)\leq6(k+1)^2$.
-- source:
--   https://github.com/l46430640-del/ERA-STATISTICS-FORMAL/blob/d74c241819f896ab8d050b21ace80c8e90eabd9e/BianchiIX/Algebra/EntranceBounds.lean#L78-L94

import Definitions.hex_f6.hex_70.Def_BianchiIX_Algebra_Flow
import Definitions.hex_e4.hex_2c.Def_BianchiIX_Algebra_Coordinates
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open BianchiIX

theorem BianchiIX.entrance_denom_bounds {k m u v w : ℝ} (hk : 7 / 4 ≤ k)
    (hm : 4 / 5 * k ≤ m - 1 ∧ m - 1 ≤ 101 / 100 * k)
    (hu : 0 ≤ u ∧ u ≤ 1 / 10000) (hv : 0 ≤ v ∧ v ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1 / 10000) :
    0 < projectiveDenom m u v w ∧ projectiveDenom m u v w ≤ 6 * (k + 1) ^ 2 := by sorry
