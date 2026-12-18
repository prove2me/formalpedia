-- Prove2me | Theorems.hex_6f.hex_98.Thm_DynApproxIdx_Main_static_one_sided_errata_oracle_index
-- name    : DynApproxIdx.Main.static_one_sided_errata_oracle_index
-- status  : Open
-- author  : @pcharalampo
-- created : 2026-12-18T00:31:33.439511+00:00
-- url     : https://prove2.me/theorems/6f9872c3-91a3-58c8-b1d7-4646f53ad1e5
-- title:
--   A static terminal-range errata index on an LCE oracle word RAM
-- statement:
--   Construct one finite deterministic word-RAM oracle program that preprocesses a static dictionary of identifier/handle pairs and then answers repeated prefix queries by pattern handle. The oracle instructions return a corpus string length, one letter, or an LCE length between two corpus suffixes. The build stores a fixed terminal label table, and each query emits inclusive rank intervals in that table. Expanding those intervals gives exactly the identifiers whose dictionary strings match the pattern as a prefix under the chosen edit or mismatch budget. A query may report each edit identifier at most $3^k$ times, and each mismatch identifier at most once. Identical dictionary strings may have distinct identifiers.
--
--   Measure actual oracle-machine steps and peak occupied memory words. For a corpus bounded by $N$, budget $k\le\log_2 N$, and a dictionary of size $n$, require build time and space $O((n+1)F L^e)$ and query time, terminal copies per identifier and number of emitted intervals $O(F L^e)$, where $L=\log_2N$ and $F=(cL)^k/k!$. The bound is uniform in the dictionary and admitted word width. A query returns to the same reader with the built heap restored. This is the oracle-program construction; a native implementation of the oracle calls is a separate obligation.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b. The finite oracle machine and immutable numeric terminal-table layout are formalization choices.

import Definitions.hex_33.hex_db.Def_DynApproxIdx_Main_StaticErrataOracleIndex

theorem DynApproxIdx.Main.static_one_sided_errata_oracle_index :
    ∃ (P : DynApproxIdx.Main.StaticErrataOracleIndex.OracleProgram) (c A : ℝ) (e d : ℕ),
      DynApproxIdx.Main.StaticErrataOracleIndex.Realizes P c A e d := by sorry
