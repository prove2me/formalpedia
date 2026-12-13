-- Prove2me | Theorems.hex_5d.hex_40.Thm_MindUpload_ModeErasure_exactFourSampleOneErasureModalCriterion
-- name    : MindUpload.ModeErasure.exactFourSampleOneErasureModalCriterion
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T14:40:37.97186+00:00
-- url     : https://prove2.me/theorems/5d402c55-90fa-5894-9da8-620da106cdc5
-- title:
--   When any three of four samples identify both modal amplitudes and a baseline
-- statement:
--   LeanNeuro asks what measurements are sufficient for state reconstruction. In a synthetic discrete-time model the scalar readout at time $t$ is $a+b p^t+c q^t$, where $p,q$ are known real multipliers, $a$ is an unknown constant baseline, and $b,c$ are unknown amplitudes. Multipliers can be negative, allowing alternating sign. The experiment schedules times $0,1,2,3$; one reading may be missing and its time is known. The remaining readings are exact. The time-zero convention is $p^0=q^0=1$ even for a zero multiplier.
--
--   Prove that, whichever single reading is missing, the remaining three identify $(a,b,c)$ uniquely if and only if
--   $$
--   (p-1)(q-1)(q-p)pq(1+p+q)(p+q+pq)\ne0.
--   $$
--   For instance, $p=-1/3$ and $q=-2/3$ are distinct stable nonzero multipliers, and all three parameters are identifiable at times $0,1,2$, but not at $0,1,3$. The Lean statement tests injectivity by showing that the only parameter difference producing three zero readings is zero. This is a noiseless criterion for known multipliers; it does not estimate the multipliers or guarantee numerical stability near a failure point.
-- source:
--   https://mind-upload.com/projects/leanneuro/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MindUpload.ModeErasure

def uniqueAmplitudes (p q : ℝ) (i j k : ℕ) : Prop :=
  ∀ a b c : ℝ,
    a + b*p^i + c*q^i = 0 →
    a + b*p^j + c*q^j = 0 →
    a + b*p^k + c*q^k = 0 →
    a = 0 ∧ b = 0 ∧ c = 0

theorem exactFourSampleOneErasureModalCriterion (p q : ℝ) :
    (uniqueAmplitudes p q 0 1 2 ∧ uniqueAmplitudes p q 0 1 3 ∧
     uniqueAmplitudes p q 0 2 3 ∧ uniqueAmplitudes p q 1 2 3) ↔
    (p-1)*(q-1)*(q-p)*p*q*(1+p+q)*(p+q+p*q) ≠ 0 := by sorry

end MindUpload.ModeErasure
