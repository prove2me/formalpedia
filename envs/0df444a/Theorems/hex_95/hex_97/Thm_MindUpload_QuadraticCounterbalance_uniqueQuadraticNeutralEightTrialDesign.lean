-- Prove2me | Theorems.hex_95.hex_97.Thm_MindUpload_QuadraticCounterbalance_uniqueQuadraticNeutralEightTrialDesign
-- name    : MindUpload.QuadraticCounterbalance.uniqueQuadraticNeutralEightTrialDesign
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-14T16:33:02.300229+00:00
-- url     : https://prove2.me/theorems/9597843f-8cf4-5d91-8b9a-c3ac0007dbbf
-- title:
--   The unique eight-trial order canceling quadratic drift and its sharp remaining bias
-- statement:
--   Consider a model-validation comparison with eight equally spaced trials, indexed by $i=0,\ldots,7$. Each trial is assigned to A or B, four per condition. Compare the two group means, and assume the only nuisance is an additive baseline $d_i$. Normalize by requiring the first trial to be A. Prove that the order $\mathrm{ABBABAAB}$ is the unique order whose difference of means cancels every quadratic baseline $d_i=u+vi+wi^2$. In Lean, cancellation is expressed by the three zero signed moments for degrees 0, 1 and 2.
--
--   Now allow nonquadratic drift with $|d_{i+3}-3d_{i+2}+3d_{i+1}-d_i|\le M$ for each $i=0,\ldots,4$, where $M\ge0$. Prove that the chosen order has worst-case absolute baseline bias in the difference of means exactly
--   $$2M.$$
--   Equivalently, the guaranteed tolerance $F$ holds for every allowed trace if and only if $F\ge2M$. This measures the deterministic sensitivity of a fixed comparison protocol to temporal curvature that changes between trials. It assumes equal spacing and no carryover, and provides neither a biological drift model nor a statistical power guarantee.
-- source:
--   https://mind-upload.com/validation.html

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace MindUpload.QuadraticCounterbalance

def s (b : Bool) : ℤ := if b then 1 else -1

def Balanced (b c d e f g h : Bool) : Prop :=
  let B := s b; let C := s c; let D := s d; let E := s e
  let F := s f; let G := s g; let H := s h
  1+B+C+D+E+F+G+H=0 ∧
  B+2*C+3*D+4*E+5*F+6*G+7*H=0 ∧
  B+4*C+9*D+16*E+25*F+36*G+49*H=0

def Delta3 (a b c d : ℝ) : ℝ := -a+3*b-3*c+d

def Robust (M F : ℝ) : Prop :=
  ∀ a b c d e f g h : ℝ,
    |Delta3 a b c d| ≤ M → |Delta3 b c d e| ≤ M →
    |Delta3 c d e f| ≤ M → |Delta3 d e f g| ≤ M →
    |Delta3 e f g h| ≤ M →
    |a-b-c+d-e+f+g-h| ≤ 4*F

theorem uniqueQuadraticNeutralEightTrialDesign (M F : ℝ) (hM : 0 ≤ M) :
    (∀ b c d e f g h : Bool, Balanced b c d e f g h ↔
      (b,c,d,e,f,g,h) = (false,false,true,false,true,true,false)) ∧
    (Robust M F ↔ 2*M ≤ F) := by sorry

end MindUpload.QuadraticCounterbalance
