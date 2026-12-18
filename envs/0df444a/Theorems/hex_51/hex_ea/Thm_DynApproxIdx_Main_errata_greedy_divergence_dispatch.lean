-- Prove2me | Theorems.hex_51.hex_ea.Thm_DynApproxIdx_Main_errata_greedy_divergence_dispatch
-- name    : DynApproxIdx.Main.errata_greedy_divergence_dispatch
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T00:03:47.553487+00:00
-- url     : https://prove2.me/theorems/51ea86e4-e918-57d1-bb2f-db000b561dbb
-- title:
--   Correctness of one heavy-reference edit dispatch
-- statement:
--   Given a reference word, the existing dispatch function compares the first divergence depths of the pattern and dictionary word. It corrects the side that diverged first or handles their common divergence directly. For every reference word and remaining budget $k$, prove that the resulting number of accepting branches equals the number in the existing greedy prefix matcher with budget $k+1$. The equality counts accepting branches with multiplicity and includes exhausted patterns and dictionary words.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b. The operational branch definitions are in the registered DynApproxIdx_Main_ErrataDivergence module.

import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

theorem DynApproxIdx.Main.errata_greedy_divergence_dispatch
    (k : ℕ) (reference pattern text : DynApproxIdx.Main.ErrataDivergence.Word) :
    DynApproxIdx.Main.ErrataDivergence.dispatch k reference pattern text =
      DynApproxIdx.Main.GreedyPrefix.reports (k+1) pattern text := by sorry
