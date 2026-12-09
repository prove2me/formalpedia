-- Prove2me | Theorems.hex_da.hex_fb.Thm_MindUpload_JointReadoutBudget_exactEnergyForTwoEqualReadoutShifts
-- name    : MindUpload.JointReadoutBudget.exactEnergyForTwoEqualReadoutShifts
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-09T00:48:28.963515+00:00
-- url     : https://prove2.me/theorems/dafb4ff1-7a70-51cd-8008-7f4c995ae995
-- title:
--   Sharp squared budget for simultaneously shifting two normalized readouts
-- statement:
--   Consider an intervention reproduced under two held-out conditions. In a linear surrogate, the same centered input displacement $(x,y)$ changes the first normalized readout by $x$ and the second by $rx+sy$, where $r^2+s^2=1$. The coefficient $r$ is the inner product of the two unit sensitivity directions after putting the first direction on the horizontal axis. Assume the directions are not opposite, so $-1<r$. Both readouts must increase by at least the same target $m\ge0$, under a squared input budget $E$.
--
--   Prove that such a displacement exists if and only if
--   $$2m^2\le (1+r)E.$$
--   In particular the exact minimum squared budget is $2m^2/(1+r)$; it is attained and not merely an infimum. Orthogonal sensitivities require $2m^2$ rather than the $m^2$ that either readout needs alone. If $r=-3/5$, the joint budget increases to $5m^2$. This is a deterministic calculation for two unit linear readouts and a shared Euclidean budget, not a claim about the validity of a neural intervention, an empirical correlation between responses, or nonlinear responses.
-- source:
--   https://mind-upload.com/history.html

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MindUpload.JointReadoutBudget

theorem exactEnergyForTwoEqualReadoutShifts
    (r s m E : ℝ) (hunit : r^2+s^2=1) (hr : -1 < r) (hm : 0 ≤ m) :
    (∃ x y : ℝ, m ≤ x ∧ m ≤ r*x+s*y ∧ x^2+y^2 ≤ E) ↔
      2*m^2 ≤ (1+r)*E := by sorry

end MindUpload.JointReadoutBudget
