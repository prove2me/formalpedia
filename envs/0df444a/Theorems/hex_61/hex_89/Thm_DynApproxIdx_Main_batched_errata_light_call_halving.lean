-- Prove2me | Theorems.hex_61.hex_89.Thm_DynApproxIdx_Main_batched_errata_light_call_halving
-- name    : DynApproxIdx.Main.batched_errata_light_call_halving
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:32:34.101791+00:00
-- url     : https://prove2.me/theorems/6189d140-e4f3-5588-a54f-8a0ad25c088f
-- title:
--   The unchanged-budget call emitted by the edit index halves the dictionary
-- statement:
--   Every unchanged-budget call in the actual batched edit search has at most half the original number of dictionary entries and a strictly shorter query. Its population is bounded by the exact trie child for the first off-reference query letter. Entries with repeated identifiers or strings are counted with full multiplicity.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted errata search.

import Definitions.hex_74.hex_01.Def_DynApproxIdx_Main_ErrataLightCalls

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.MajorityReference DynApproxIdx.Main.ErrataLightCalls

theorem batched_errata_light_call_halving (p : Word) (db : List Entry) (q : Word) (sub : List Entry)
    (mem : Call.same q sub ∈ batch (heavy (db.map Prod.snd)) p db) :
    sub.length ≤ population (heavy (db.map Prod.snd)) p db ∧
    2*sub.length ≤ db.length ∧ q.length < p.length := by sorry
end DynApproxIdx.Main
