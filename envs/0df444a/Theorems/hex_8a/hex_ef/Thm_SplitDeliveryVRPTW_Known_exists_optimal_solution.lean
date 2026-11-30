-- Prove2me | Theorems.hex_8a.hex_ef.Thm_SplitDeliveryVRPTW_Known_exists_optimal_solution
-- name    : SplitDeliveryVRPTW.Known.exists_optimal_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:02.878621+00:00
-- url     : https://prove2.me/theorems/8aef3f2c-5cb5-4dd9-865d-85ae2832fb00
-- title:
--   Existence of an optimal SDVRPTW solution
-- statement:
--   **Existence of an optimal solution.** Let an SDVRPTW instance have travel times and costs satisfying the triangle inequality, and suppose it admits a feasible solution. Then it admits an optimal solution: a feasible solution $S^\star$ with
--
--   $$\operatorname{cost}(S^\star) \le \operatorname{cost}(S) \quad \text{for every feasible solution } S.$$
--
--   The feasible set is infinite (real quantities, walks of unbounded length, any number of vehicles), so this is not automatic; the paper takes it for granted when it speaks of "an optimal solution". It is the starting point of every structural statement about optimal solutions in §2 of the paper.
-- source:
--   Desaulniers, Branch-and-Price-and-Cut for the Split-Delivery Vehicle Routing Problem with Time Windows, Operations Research 58(1):179–192 (2010), https://doi.org/10.1287/opre.1090.0713, p. 181, Section 2, implicit in Remark 1, Theorem 1 and Corollaries 1–2 ('there exists an optimal solution')

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

/-- Existence of an optimum: an SDVRPTW instance satisfying the triangle inequality that admits a
feasible solution admits an optimal solution. -/
theorem exists_optimal_solution {n : ℕ} (I : Instance n) (hTri : I.TriangleInequality)
    (hFeas : ∃ S : Solution I, S.Feasible) : ∃ S : Solution I, S.IsOptimal := by sorry

end SplitDeliveryVRPTW.Known
