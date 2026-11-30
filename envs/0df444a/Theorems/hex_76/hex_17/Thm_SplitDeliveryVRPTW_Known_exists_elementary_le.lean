-- Prove2me | Theorems.hex_76.hex_17.Thm_SplitDeliveryVRPTW_Known_exists_elementary_le
-- name    : SplitDeliveryVRPTW.Known.exists_elementary_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:07.722746+00:00
-- url     : https://prove2.me/theorems/7617ea9f-4676-5282-bba3-f96980f62121
-- title:
--   Every feasible solution is dominated by one with elementary routes
-- statement:
--   Consider an SDVRPTW instance whose travel times and costs satisfy the triangle inequality. For every feasible solution $S$ there is a feasible solution $S'$ with
--
--   $$\operatorname{cost}(S') \le \operatorname{cost}(S)$$
--
--   in which every route is elementary, i.e. visits each customer at most once.
--
--   This is the solution-by-solution form of Remark 1; it is the normalization step used to prove that an optimal solution exists, since elementary routes come in finitely many patterns.
-- source:
--   Desaulniers, Branch-and-Price-and-Cut for the Split-Delivery Vehicle Routing Problem with Time Windows, Operations Research 58(1):179–192 (2010), https://doi.org/10.1287/opre.1090.0713, p. 181, Section 2, Remark 1 (Gendreau et al. 2006)

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

/-- Under the triangle inequality, every feasible solution is dominated by a feasible solution,
of no larger cost, all of whose routes are elementary (visit each customer at most once). -/
theorem exists_elementary_le {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (S : Solution I) (hS : S.Feasible) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ ∀ f, (S'.routes f).visits.Nodup := by sorry

end SplitDeliveryVRPTW.Known
