-- Prove2me | Theorems.hex_55.hex_40.Thm_SplitDeliveryVRPTW_Known_exists_route_drop_zero_visit
-- name    : SplitDeliveryVRPTW.Known.exists_route_drop_zero_visit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:14:07.217955+00:00
-- url     : https://prove2.me/theorems/5540753f-efb0-478a-9d50-5008d085fef8
-- title:
--   Shortcut lemma: a visit delivering nothing can be removed from a feasible route
-- statement:
--   **Shortcut lemma.** Consider an SDVRPTW instance whose travel times and costs satisfy the triangle inequality. Let $r$ be a feasible route with customer visits $v_1,\dots,v_m$ (repetitions allowed), schedule and delivered quantities $q_1,\dots,q_m$, and suppose that the quantity delivered at the visit $v_{p+1}$ is $q_{p+1}=0$. Then there is a feasible route $r'$ such that
--
--   1. the visit list of $r'$ is a sublist of $v_1,\dots,v_m$ with strictly fewer entries;
--   2. $r'$ delivers to every customer exactly what $r$ delivers;
--   3. $\operatorname{cost}(r') \le \operatorname{cost}(r)$.
--
--   This is the basic "remove a visit and shortcut" step behind all exchange arguments for split-delivery routing: the shortcut arc exists because the time windows and the triangle inequality on travel times make the old schedule feasible for it, and the triangle inequality on costs makes it no more expensive. When the two neighbours of the removed visit are the same customer, the shortcut also merges these two visits.
--
--   **Formalization Note** Visits are indexed from $0$ in Lean, so the hypothesis reads `r.qty p = 0` with `p < r.visits.length`.
-- source:
--   Desaulniers, Branch-and-Price-and-Cut for the Split-Delivery Vehicle Routing Problem with Time Windows, Operations Research 58(1):179–192 (2010), https://doi.org/10.1287/opre.1090.0713, p. 181, Section 2, shortcut step underlying Remark 1 and Theorem 1 (Dror–Trudeau 1989/1990; Gendreau et al. 2006)

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution

namespace SplitDeliveryVRPTW.Known

/-- Shortcut lemma: under the triangle inequality, a customer visit of a feasible route at which
nothing is delivered can be removed: there is a feasible route whose visit list is a sublist of
the original one with fewer visits, delivering the same amount to every customer, at no larger
cost. -/
theorem exists_route_drop_zero_visit {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (r : Route I) (p : ℕ) (hp : p < r.visits.length) (hq : r.qty p = 0) :
    ∃ r' : Route I, r'.visits.length < r.visits.length ∧
      (∀ i, r'.delivered i = r.delivered i) ∧ r'.cost ≤ r.cost ∧
      r'.visits.Sublist r.visits := by sorry

end SplitDeliveryVRPTW.Known
