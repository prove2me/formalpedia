-- Prove2me | Theorems.hex_ac.hex_a0.Thm_DynApproxIdx_Main_errata_divergence_dispatch
-- name    : DynApproxIdx.Main.errata_divergence_dispatch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:55:18.703409+00:00
-- url     : https://prove2.me/theorems/aca09d96-c09d-5f9b-8db8-912764842c83
-- title:
--   Exact dictionary- and query-side reductions at an errata-path divergence
-- statement:
--   An explicit dispatch along any reference path preserves the successful branch count of the greedy prefix-edit search for every labeled dictionary entry. Dictionary-first divergence uses at most three precomputed edited strings; query-first divergence uses at most three edited queries or a direct report. At tied depth only the child sharing the next symbol retains the old error budget.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, Section 3 (errata trees).

import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.GreedyPrefix

theorem errata_divergence_dispatch (r p : Word) (dictionary : List (ℕ × Word)) (k : ℕ) :
    (dictionary.map (fun entry => (entry.1,dispatch k r p entry.2))) =
      dictionary.map (fun entry => (entry.1,reports (k+1) p entry.2)) ∧
    (∀ s, lcp r s < lcp r p →
      ((copies r s).map (reports k p)).sum = reports (k+1) p s) ∧
    (∀ s, lcp r p < lcp r s →
      (if lcp r p = p.length then 1 else ((patterns r p).map (fun q => reports k q s)).sum) =
        reports (k+1) p s) ∧
    (∀ s, (copies r s).length ≤ 3) ∧ (patterns r p).length ≤ 3 := by sorry
end DynApproxIdx.Main
