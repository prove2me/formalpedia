-- Prove2me | Theorems.hex_71.hex_0b.Thm_RamanujanLostNotebook_PartI_entry_8_5_1_a
-- name    : RamanujanLostNotebook.PartI.entry_8_5_1_a
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T03:04:47.131349+00:00
-- url     : https://prove2.me/theorems/710b971f-f54c-43e2-b137-5e823043aea9
-- title:
--   Tail recurrence of the continued fraction u_lambda
-- statement:
--   Define the depth-N continuants of 0+K(a_k/b_k) with a_1=1, a_k=-1 for k>=2 and b_k=1+exp((lambda+k)*x), which is the continued fraction u_lambda of (8.5.1). For every real lambda, for all sufficiently small x>0, the depth-N denominators of u_lambda and u_(lambda-1) are eventually nonzero, both sequences of depth-N quotients converge to real limits u and v, v is nonzero, and u+1/v=1+exp(lambda*x). Convergence is a conclusion, not a premise. Differs from the printed source: the print states (8.5.2) for 'x -> 0' without a domain. We state it one-sidedly as x -> 0 from above, for every real lambda and all sufficiently small x>0, and conclude convergence of both continued fractions. For x<0 the same fraction does not converge (at x=-0.05 and -0.1 with lambda=0.3 and 2.3 the depth 600 to 603 quotients cycle with adjacent gaps 0.37 to 191), so the printed two-sided reading is not asserted; the editors treat that case through solutions of the difference equation (see the companion statement for (8.5.3)). The restriction to x>0 is ours. Own checks at 60 digits (depth 4000 and 4001, lambda in {-3.7,-0.6,0.3,2.3,-0.5}, x in {0.1,0.01,0.002}): adjacent-depth gaps at most 7.8e-62, recurrence residual at most 1.7e-59, denominators nonzero; the independent audit reports residual at most 2.9e-49 at 50 digits. Numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Differs from the printed source: the print states (8.5.2) for 'x -> 0' without a domain. We state it one-sidedly as x -> 0 from above, for every real lambda and all sufficiently small x>0, and conclude convergence of both continued fractions. For x<0 the same fraction does not converge (at x=-0.05 and -0.1 with lambda=0.3 and 2.3 the depth 600 to 603 quotients cycle with adjacent gaps 0.37 to 191), so the printed two-sided reading is not asserted; the editors treat that case through solutions of the difference equation (see the companion statement for (8.5.3)). The restriction to x>0 is ours. Own checks at 60 digits (depth 4000 and 4001, lambda in {-3.7,-0.6,0.3,2.3,-0.5}, x in {0.1,0.01,0.002}): adjacent-depth gaps at most 7.8e-62, recurrence residual at most 1.7e-59, denominators nonzero; the independent audit reports residual at most 2.9e-49 at 50 digits. Numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 8, Entry 8.5.1, p. 214, eq. (8.5.2).

import Mathlib
import Definitions.hex_55.hex_b7.Def_RamanujanLostNotebook_PartI_ch08_ch08CF

namespace RamanujanLostNotebook.PartI
theorem entry_8_5_1_a (lambda : ℝ) :
    ∀ᶠ x : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ∃ u v : ℝ,
        (∀ᶠ N : ℕ in Filter.atTop,
          (ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda + k) * x) : ℝ) : ℂ)) 0 N).2 ≠ 0 ∧
          (ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda - 1 + k) * x) : ℝ) : ℂ)) 0 N).2 ≠ 0) ∧
        Filter.Tendsto (fun N : ℕ =>
          let c := ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda + k) * x) : ℝ) : ℂ)) 0 N
          c.1 / c.2) Filter.atTop (nhds (u : ℂ)) ∧
        Filter.Tendsto (fun N : ℕ =>
          let c := ch08CF (fun k : ℕ => if k = 1 then (1 : ℂ) else -1)
            (fun k : ℕ => 1 + ((Real.exp ((lambda - 1 + k) * x) : ℝ) : ℂ)) 0 N
          c.1 / c.2) Filter.atTop (nhds (v : ℂ)) ∧
        v ≠ 0 ∧ u + 1 / v = 1 + Real.exp (lambda * x) := by sorry
end RamanujanLostNotebook.PartI
