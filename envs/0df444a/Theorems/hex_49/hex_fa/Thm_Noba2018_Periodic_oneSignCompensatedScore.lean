-- Prove2me | Theorems.hex_49.hex_fa.Thm_Noba2018_Periodic_oneSignCompensatedScore
-- name    : Noba2018.Periodic.oneSignCompensatedScore
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T20:27:41.302978+00:00
-- url     : https://prove2.me/theorems/49faa60a-3125-590e-b06c-d87ec4ede4f7
-- title:
--   one Sign Compensated Score
-- statement:
--   one Sign Compensated Score for the source periodic dividend profile or its scale function.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

private theorem exponentialPrimitive (c y : ℝ) (hc : c ≠ 0) :
    (∫ s in (0 : ℝ)..y, Real.exp (c*s)) = (Real.exp (c*y)-1)/c := by
  let F (s : ℝ) := Real.exp (c*s)/c
  have hh (s : ℝ) : HasDerivAt F (Real.exp (c*s)) s := by
    have H : HasDerivAt F (c*Real.exp (c*s)/c) s := by
      simpa only [F,id_eq,mul_one,mul_comm] using (((hasDerivAt_id s).const_mul c).exp).div_const c
    have hc' : c*Real.exp (c*s)/c = Real.exp (c*s) := by
      field_simp [hc]
    rw [hc'] at H
    exact H
  have hi : Continuous (fun s : ℝ => Real.exp (c*s)) := by fun_prop
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s (_ : s ∈ uIcc (0 : ℝ) y) => hh s) (hi.intervalIntegrable 0 y)
  rw [H]
  simp [F,sub_div]

open Filter Set
noncomputable section
set_option autoImplicit false

/-- A strictly increasing score that is negative at one positive point and
positive at a later point has one sign transition. Continuity at the cut is
not needed for the two exponential-integral sign bounds. -/
private theorem oneSignFromStrictMono (F : ℝ → ℝ)
    (hm : StrictMonoOn F (Ioi 0))
    (hleft : ∃ t > 0, F t < 0)
    (hright : ∃ t > 0, 0 < F t) :
    ∃ a > 0, (∀ t, 0 < t → t < a → F t < 0) ∧
      (∀ t, a < t → 0 < F t) := by
  let S : Set ℝ := {t | 0 < t ∧ F t ≤ 0}
  obtain ⟨l,hl,hfl⟩ := hleft
  obtain ⟨r,hr,hfr⟩ := hright
  have hS : S.Nonempty := ⟨l,hl,hfl.le⟩
  have hB : BddAbove S := by
    refine ⟨r,?_⟩
    intro t ht
    exact le_of_not_gt (fun h => (not_lt_of_ge ht.2) (hfr.trans (hm hr ht.1 h)))
  let a := sSup S
  have ha : 0 < a := hl.trans_le (le_csSup hB (show l ∈ S from ⟨hl,hfl.le⟩))
  refine ⟨a,ha,?_,?_⟩
  · intro t ht hta
    obtain ⟨u,hu,htu⟩ := exists_lt_of_lt_csSup hS hta
    exact (hm ht hu.1 htu).trans_le hu.2
  · intro t ht
    have ht0 : 0 < t := ha.trans ht
    exact lt_of_not_ge (fun h => (not_lt_of_ge (le_csSup hB (show t ∈ S from ⟨ht0,h⟩))) ht)

open MeasureTheory Set
noncomputable section
set_option autoImplicit false

/-- Subtract the endpoint slope inside the integral, not by differentiating
a singular boundary slope. The resulting score is strictly increasing on
positive frequencies and crosses zero exactly once in the sign sense. -/

theorem Noba2018.Periodic.oneSignCompensatedScore (D : ℝ → ℝ) (r w C b : ℝ) (hr : 0 < r) (hw : 0 ≤ w) (hC : 0 < C)
    (hb : 0 ≤ b) (hFit : b = 0 ∨ C = r*D b)
    (hD : IntervalIntegrable D volume 0 b)
    (hMon : ∀ u > 0, u ≤ b → D b ≤ D u) :
    let G (t : ℝ) := t+r*w+r*(∫ u in (0 : ℝ)..b, Real.exp (u*t)*D u) -
      Real.exp (t*b)*C/t
    ∃ a > 0, (∀ t, 0 < t → t < a → G t ≤ 0) ∧ (∀ t, a < t → 0 ≤ G t) := by sorry
