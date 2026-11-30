-- Prove2me | Theorems.hex_72.hex_de.Thm_StudentTeacher976_Adaptivity_oracle_query_bit_length_le_elapsed_time
-- name    : StudentTeacher976.Adaptivity.oracle_query_bit_length_le_elapsed_time
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:58:22.916143+00:00
-- url     : https://prove2.me/theorems/72de90c4-b7c5-51f8-b91c-1d0dfe6f2fd8
-- title:
--   Query bit length is bounded by elapsed transitions
-- statement:
--   For the published finite transition-table oracle machine $M$, let $O$ be any Boolean oracle, $x$ any binary input, and $t\in\mathbb N$ any elapsed time. The query tape starts empty. Its readable bit prefix after $t$ transitions satisfies
--
--   $$|\operatorname{queryword}(M^O(x,t))|\le t.$$
--
--   This holds at every time, whether or not the configuration is in a query state or has halted, and is independent of the original input length on the work tape. It follows from the actual tape updates: a normal transition writes one query-tape cell at its current head, and an oracle transition changes only the state. This supplies a clock-based word-width bound for actual queries in oracle simulation and advice tables.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Section3.1 pp20–22 (polynomial-clock oracle students and their simulation). Operational supporting lemma for the published QAdvFew.PoQOracle.OTM: init gives an empty query tape, ordinary step writes one cell, query-state step leaves both tapes unchanged.

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.oracle_query_bit_length_le_elapsed_time (M : OTM) (O : Oracle) (x : Word) (t : ℕ) :
    (OTM.readBits (M.runCfg O x t).query (M.runCfg O x t).qhi).length ≤ t := by sorry
