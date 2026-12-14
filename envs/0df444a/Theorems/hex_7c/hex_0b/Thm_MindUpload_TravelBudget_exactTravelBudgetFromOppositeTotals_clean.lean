-- Prove2me | Theorems.hex_7c.hex_0b.Thm_MindUpload_TravelBudget_exactTravelBudgetFromOppositeTotals_clean
-- name    : MindUpload.TravelBudget.exactTravelBudgetFromOppositeTotals_clean
-- status  : Proved
-- author  : @YannFournier
-- created : 2026-12-14T11:43:39.947345+00:00
-- url     : https://prove2.me/theorems/7c0b6d34-e833-565f-9781-f9cabd7c532f
-- title:
--   Exact travel budget from opposite totals (clean version)
-- statement:
--   **Setting.** Fix a capacity $C\ge 1$ and a tick budget $T\in\mathbb N$. A *trace* consists of updates, each of which is either a rise or a fall by an amount $x$ with $0\le x\le C$. Write $\mathrm{Travel}_C(u,d,P,Q)$ for the statement that some trace has exactly $u$ rises with total rise $P$ and exactly $d$ falls with total fall $Q$. Let $\mathrm{slots}(a,C)=\lceil a/C\rceil$ denote the least number of updates of size at most $C$ whose sizes sum to $a$.
--
--   **Statement.** For every $C\ge 1$, $T$, $P$ and $Q$,
--   $$\Big(\exists\, u,d\in\mathbb N:\ u+d\le T \ \wedge\ \mathrm{Travel}_C(u,d,P,Q)\Big)\iff \Big\lceil \tfrac{P}{C}\Big\rceil+\Big\lceil \tfrac{Q}{C}\Big\rceil\le T .$$
--
--   In words: a trace with at most $T$ updates, total rise exactly $P$ and total fall exactly $Q$ exists if and only if the rises and the falls can be covered separately by $\lceil P/C\rceil$ and $\lceil Q/C\rceil$ updates, which together fit in the budget. For example, with $C=4$, $P=5$, $Q=4$ one needs $\lceil 5/4\rceil+\lceil 4/4\rceil=3$ ticks.
--
--   This is a clean re-publication of the Prove2Me theorem cf6dd5ca-5bcc-5e67-8a4a-3a782e1f7c30 (MindUpload.TravelBudget.exactTravelBudgetFromOppositeTotals), with the same statement but with its definitions moved into the platform definition module MindUpload_TravelBudget_defs.
--
--   **Formalization Note** The predicate Travel and the function slots (natural-number ceiling division) are imported from Definitions.Def_MindUpload_TravelBudget_defs. The hypothesis $0<C$ is explicit.
-- source:
--   https://mind-upload.com/science.html (clean re-publication of Prove2Me theorem cf6dd5ca-5bcc-5e67-8a4a-3a782e1f7c30)

import Mathlib
import Definitions.hex_04.hex_c0.Def_MindUpload_TravelBudget_defs

namespace MindUpload.TravelBudget

theorem exactTravelBudgetFromOppositeTotals_clean (cap ticks rise fall : ℕ) (hc : 0 < cap) :
    (∃ u d : ℕ, u+d ≤ ticks ∧ Travel cap u d rise fall) ↔
      slots rise cap + slots fall cap ≤ ticks := by sorry

end MindUpload.TravelBudget
