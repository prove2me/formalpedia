-- Prove2me | Theorems.hex_8f.hex_bb.Thm_LoeffenRenaud2010_tail_example
-- name    : LoeffenRenaud2010.tail_example
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:10:43.686581+00:00
-- url     : https://prove2.me/theorems/8fbb3663-30cc-5377-b378-5e068c9929c0
-- title:
--   Section 1.3: log-convex tail with a non-log-convex jump density
-- statement:
--   For $0<\lambda<1$ put $a=1/(1-\lambda)$ and define $T(x)=e^{2-x}$ for $0<x<a$ and $T(x)=e^{1-\lambda x}$ for $x\ge a$. Define $p(x)=e^{2-x}$ for $0<x<a$ and $p(x)=\lambda e^{1-\lambda x}$ for $x\ge a$. Let $\nu$ be the measure on negative jump sizes with density $p(-y)$ for $y<0$ and zero elsewhere. Then $\nu$ is a Lévy measure supported on the negative half-line, its tail equals $T$ at every positive argument, and $T$ is log-convex. There is no measurable nonnegative log-convex version of the density in positive jump-magnitude coordinates.
-- source:
--   Loeffen and Renaud (2010), Insurance: Mathematics and Economics 46(1), 98–108, doi:10.1016/j.insmatheco.2009.09.006; accepted manuscript dated 21 September 2009, https://pure.manchester.ac.uk/ws/portalfiles/portal/24537020/POST-PEER-REVIEW-NON-PUBLISHERS.PDF, manuscript pp. 6.

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem LoeffenRenaud2010.tail_example
 :
    ∀ l : ℝ, 0 < l → l < 1 →
      let a := 1/(1-l)
      let T := fun x : ℝ => if x < a then Real.exp (2-x) else Real.exp (1-l*x)
      let p := fun x : ℝ => if x < a then Real.exp (2-x) else l*Real.exp (1-l*x)
      let ν := volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (p (-y)) else 0)
      LoeffenRenaud2010.LogConvex T ∧
      (∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν) < ⊤ ∧
      ν (Ici (0 : ℝ)) = 0 ∧
      (∀ x > (0 : ℝ), LoeffenRenaud2010.jumpTail ν x = T x) ∧
      ¬ (∃ g : ℝ → ℝ, LoeffenRenaud2010.LogConvex g ∧
        Measurable (fun y : ℝ => if 0 < y then g y else 0) ∧
        ν = volume.withDensity (fun y : ℝ => if y < 0 then ENNReal.ofReal (g (-y)) else 0)) := by sorry
