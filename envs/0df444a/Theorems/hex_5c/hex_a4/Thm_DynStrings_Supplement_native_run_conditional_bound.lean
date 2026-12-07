-- Prove2me | Theorems.hex_5c.hex_a4.Thm_DynStrings_Supplement_native_run_conditional_bound
-- name    : DynStrings.Supplement.native_run_conditional_bound
-- status  : Proved
-- author  : @ajhconway
-- created : 2026-12-07T16:54:55.893312+00:00
-- url     : https://prove2.me/theorems/5ca433d5-72f8-595f-8506-5e3f0a98991b
-- title:
--   A conditional bound for a Word-RAM run after an adaptive coin position
-- statement:
--   Start with a fixed Word-RAM configuration and run a first program for a fixed number of instructions. Let E be any event specified by the resulting configuration. From that configuration, start a second program with the same coin position and run it for a fixed number of instructions. Suppose a bad output event has probability at most p for each fixed starting configuration arising from an admissible first output. Then the probability of E and the bad output together is at most p times the probability of E. The second program may consume a variable number of coins.
-- source:
--   Supporting lemma for the Word-RAM audit of Duyster, Kociumaka, and Komlós, Optimal Dynamic Strings in Compressed Space, Appendix A.1. https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1243.pdf

import Definitions.hex_33.hex_f3.Def_DynStrings_Supplement_WordRAM

open DynStrings.Supplement MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem DynStrings.Supplement.native_run_conditional_bound {w : ℕ} (junk : ℕ → ℕ → BitVec w)
    (before after : Program) (initial : Config w) (first second : ℕ)
    (event : Config w → Prop) (input : Config w → Config w) (test : Config w → Prop)
    (cursor : ∀ c, (input c).mem.coin = c.mem.coin) (p : ENNReal)
    (uniform : ∀ c, event c → coinLaw {ω | test (run junk after ω (input c) second)} ≤ p) :
    let prior (ω : Coins) := run junk before ω initial first
    let E := {ω | event (prior ω)}
    coinLaw (E ∩ {ω | test (run junk after ω (input (prior ω)) second)}) ≤ coinLaw E * p := by sorry
