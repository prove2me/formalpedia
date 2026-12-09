-- Prove2me | Theorems.hex_d0.hex_d4.Thm_DynApproxIdx_Main_amortize_static_errata_dictionaries
-- name    : DynApproxIdx.Main.amortize_static_errata_dictionaries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:48:25.181971+00:00
-- url     : https://prove2.me/theorems/d0d4732c-540f-5cd1-a32a-42fb0da24af0
-- title:
--   Per-identifier storage accounting on actual static dictionaries
-- statement:
--   The physically enumerable lists of weighted-group dictionaries charge at most two rank reserves per original occurrence of an identifier, while retaining the lower-rank reserve of every exact bucket. The estimate holds for repeated keys, repeated IDs and every monotone rank-dependent cost, with room for three edited variants of each entry.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, index construction and space.

import Definitions.hex_61.hex_45.Def_DynApproxIdx_Main_StaticBucketStorage

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.StaticCatalogs DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.StaticHandleCharge DynApproxIdx.Main.StaticBucketStorage

theorem amortize_static_errata_dictionaries (xs : List Entry) (id : ℕ) (tag : Entry → ℕ) (F : ℕ → ℕ) (mon : Monotone F) :
    let bs := bins tag xs
    let leaves := bs.map Prod.snd
    let G := fun j => F (j+2)
    storage id (fun db => F (rank (3*db.length))) (groups bs) +
      2*storage id (fun db => reserve G (rank db.length)) leaves ≤
      2*copiesOf id xs*reserve G (rank xs.length+1) := by sorry
end DynApproxIdx.Main
