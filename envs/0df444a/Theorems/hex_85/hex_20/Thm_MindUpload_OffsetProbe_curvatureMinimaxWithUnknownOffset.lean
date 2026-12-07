-- Prove2me | Theorems.hex_85.hex_20.Thm_MindUpload_OffsetProbe_curvatureMinimaxWithUnknownOffset
-- name    : MindUpload.OffsetProbe.curvatureMinimaxWithUnknownOffset
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T23:10:43.17608+00:00
-- url     : https://prove2.me/theorems/85209ff8-e38b-51af-990c-a0ed948f94de
-- title:
--   Sharp minimax curvature estimation with an unknown offset and bounded probe error
-- statement:
--   A surrogate response has the form $f(u)=c+au+bu^2$ with unknown real coefficients $a,b,c$. For any input $u\in[-U,U]$, where $U>0$, an observation is $m(u)$ with $|m(u)-f(u)|\le\varepsilon$, where $\varepsilon\ge0$ is known. No independence, distribution or smoothness assumption is imposed on the errors.
--
--   Prove that three observations at $-U,0,U$ suffice to estimate $b$ with worst-case absolute error at most $2\varepsilon/U^2$ using
--   $$\widehat b=\frac{m(U)+m(-U)-2m(0)}{2U^2}.$$
--   Also prove that no deterministic estimator, even if given the entire reported function on the interval, can guarantee smaller worst-case absolute error. The Lean statement models the reports as a total real function with an error constraint only on the interval; the lower bound therefore also holds when reports outside the interval are supplied with no guarantee.
--
--   This extends the public theory page's “Which second input identifies both coefficients?” example to an unknown additive sensor offset and adversarial bounded observations. It quantifies an unavoidable estimation error for the quadratic surrogate, not for an empirical system.
-- source:
--   https://mind-upload.com/projects/theory/#evidence-example

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace MindUpload.OffsetProbe

theorem curvatureMinimaxWithUnknownOffset
    (U ε : ℝ) (hU : 0 < U) (hε : 0 ≤ ε) :
    let r := 2*ε/U^2
    (∀ (a b c : ℝ) (m : ℝ → ℝ),
      (∀ u, |u| ≤ U → |m u - (c+a*u+b*u^2)| ≤ ε) →
      |(m U + m (-U) - 2*m 0)/(2*U^2) - b| ≤ r) ∧
    (∀ (F : (ℝ → ℝ) → ℝ) (R : ℝ),
      (∀ (a b c : ℝ) (m : ℝ → ℝ),
        (∀ u, |u| ≤ U → |m u - (c+a*u+b*u^2)| ≤ ε) →
        |F m - b| ≤ R) → r ≤ R) := by sorry

end MindUpload.OffsetProbe
