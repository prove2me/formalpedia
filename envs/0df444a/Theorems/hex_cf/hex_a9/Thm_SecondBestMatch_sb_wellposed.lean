-- Prove2me | Theorems.hex_cf.hex_a9.Thm_SecondBestMatch_sb_wellposed
-- name    : SecondBestMatch.sb_wellposed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:22:19.747122+00:00
-- url     : https://prove2.me/theorems/cfa99e84-3698-5ed8-922b-d663f90a3be8
-- title:
--   The second-best program is well posed
-- statement:
--   Let $\mathcal I$ be a matching-market instance whose priors are Borel probability measures on $[0,1]$, with trading edges $E$. Then:
--
--   1. the no-trade mechanism (always select the empty matching, no transfers) is BIC, interim IR and exactly strongly budget balanced, and its gains from trade are $0$;
--   2. every BIC, interim-IR, exactly strongly budget-balanced mechanism $(q,p,r)$ satisfies
--   $$\mathrm{GFT}(q)\le |E|.$$
--
--   Together these say that the set $\{\mathrm{GFT}(q) : (q,p,r)\ \text{feasible}\}$ whose supremum defines $\mathrm{SB}(\mathcal I)$ is nonempty and bounded above, so $\mathrm{SB}(\mathcal I)$ is a genuine supremum: every feasible mechanism has gains from trade at most $\mathrm{SB}(\mathcal I)$, and $\mathrm{SB}(\mathcal I)\ge0$.
--
--   **Formalization Note** The bound $|E|$ is crude: at every profile in $[0,1]^K$ each edge contributes $(v_i-c_j)q_{ij}\le q_{ij}\le1$.
-- source:
--   Bei–Li–Wu–Zhou, Second-Best Gains from Trade in Matching Markets, arXiv:2609.18724 (STOC 2027 submission #466, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/466.pdf), §2.3 p.9 (definition of SB) and Formalization scope of the mission (SB is a real supremum whose set is nonempty and bounded)

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_be.hex_09.Def_SecondBestMatch_IsSBFeasible
import Definitions.hex_f9.hex_d2.Def_SecondBestMatch_ordGFT

open MeasureTheory Set MatchingGFT.TightE

namespace SecondBestMatch

/-- The second-best program is well posed: the no-trade mechanism is feasible with zero gains from
trade, and every feasible mechanism has gains from trade at most `|E|`. -/
theorem sb_wellposed {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (m : Market B S) (hm : IsUnitMarket m) :
    (∃ A : Mechanism B S, IsSBFeasible m A ∧ ordGFT m A.alloc = 0) ∧
      ∀ A : Mechanism B S, IsSBFeasible m A → ordGFT m A.alloc ≤ (m.edges.card : ℝ) := by sorry

end SecondBestMatch
