-- Prove2me | Theorems.hex_cb.hex_ce.Thm_DynStrings_Supplement_native_run_conditional_exact
-- name    : DynStrings.Supplement.native_run_conditional_exact
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-09T01:29:27.375602+00:00
-- url     : https://prove2.me/theorems/cbcea511-e181-59ac-93de-6da2505267b9
-- title:
--   Exact conditional law for successive Word-RAM runs
-- statement:
--   Run a Word-RAM program from a fixed configuration for a fixed instruction budget. Let E be an event determined by the resulting configuration. Apply a fixed staging map to that configuration which preserves the next coin index, then run a second program for a fixed instruction budget. If a test of the second output has probability p when started from each fixed staged configuration associated with E, then the joint probability of E and the test equals the probability of E times p. The first program may use a variable number of coins.
-- source:
--   Supporting lemma for the exact Word-RAM cost obligation in Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Section 6 and Appendix A.1. It is derived from the verified Prove2Me conditional Word-RAM bound, theorem 5ca433d5-72f8-595f-8506-5e3f0a98991b.

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem DynStrings.Supplement.native_run_conditional_exact {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (before after : Program) (initial : Config w) (first second : ℕ)
    (event : Config w → Prop) (input : Config w → Config w) (test : Config w → Prop)
    (cursor : ∀ c, (input c).mem.coin = c.mem.coin) (p : ENNReal) (pBound : p ≤ 1)
    (uniform : ∀ c, event c → coinLaw {ω | test (run junk after ω (input c) second)} = p) :
    let prior (ω : Coins) := run junk before ω initial first
    let E := {ω | event (prior ω)}
    coinLaw (E ∩ {ω | test (run junk after ω (input (prior ω)) second)}) = coinLaw E * p := by sorry
