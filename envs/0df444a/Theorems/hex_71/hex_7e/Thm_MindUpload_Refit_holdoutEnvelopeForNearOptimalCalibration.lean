-- Prove2me | Theorems.hex_71.hex_7e.Thm_MindUpload_Refit_holdoutEnvelopeForNearOptimalCalibration
-- name    : MindUpload.Refit.holdoutEnvelopeForNearOptimalCalibration
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T14:33:11.542342+00:00
-- url     : https://prove2.me/theorems/717edd99-160b-595d-b38f-d0c8c8857f61
-- title:
--   Sharp held-out loss bounds for a one-gain refit with near-optimal calibration
-- statement:
--   A fixed-parameter sensitivity run and a restricted refit can give different results after the same wiring perturbation. Consider a finite surrogate in which adjusting one scalar gain by $t$ changes each training residual to $e_i+d_i t$ and each held-out residual to $f_j+g_jt$. Write $L(t)=\sum_i(e_i+d_it)^2$, $H(t)=\sum_j(f_j+g_jt)^2$, $A=\sum_i d_i^2>0$ and $D=\sum_j g_j^2>0$. The sums are over fixed training and held-out evaluation sets, respectively. Define $u=-\sum_i e_i d_i/A$ and $v=-\sum_j f_j g_j/D$.
--
--   For a fixed $r\ge0$, allow any calibration with $L(t)\le L(u)+Ar^2$. Let $l=u-r$, $h=u+r$ and $p=\max\{l,\min\{h,v\}\}$. Prove that the sharp lower and upper bounds on held-out loss over these allowable calibrations are
--   $$H(p)\ \le\ H(t)\ \le\ \max\{H(l),H(h)\},$$
--   and that both bounds are attained by allowable calibrations.
--
--   This question is derived from the C1 fixed-parameter versus permitted-refit comparison in the public research guide, “Reproduce public fly models and test structural errors.” It gives a sensitivity envelope, not a method for selecting a calibration using held-out responses. The affine residual assumption is part of the surrogate, not a claim that the simulator is linear in its gain.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace MindUpload.Refit

def loss {I : Type*} (s : Finset I) (e d : I → ℝ) (t : ℝ) :=
  ∑ i ∈ s, (e i + d i * t)^2

theorem holdoutEnvelopeForNearOptimalCalibration
    {I J : Type*} (train : Finset I) (test : Finset J)
    (e d : I → ℝ) (f g : J → ℝ)
    (htr : 0 < ∑ i ∈ train, (d i)^2)
    (hte : 0 < ∑ j ∈ test, (g j)^2)
    (r : ℝ) (hr : 0 ≤ r) :
    let A := ∑ i ∈ train, (d i)^2
    let t₀ := -(∑ i ∈ train, e i * d i) / A
    let v := -(∑ j ∈ test, f j * g j) / (∑ j ∈ test, (g j)^2)
    let l := t₀ - r
    let h := t₀ + r
    let p := max l (min h v)
    let lo := loss test f g p
    let hi := max (loss test f g l) (loss test f g h)
    (∀ t, loss train e d t ≤ loss train e d t₀ + A*r^2 →
      lo ≤ loss test f g t ∧ loss test f g t ≤ hi) ∧
    (∃ t, loss train e d t ≤ loss train e d t₀ + A*r^2 ∧ loss test f g t = lo) ∧
    (∃ t, loss train e d t ≤ loss train e d t₀ + A*r^2 ∧ loss test f g t = hi) := by sorry

end MindUpload.Refit
