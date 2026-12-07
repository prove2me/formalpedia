-- Prove2me | Theorems.hex_6e.hex_6d.Thm_Kyprianou_Ch10_Grey_equal_markov_transitions_give_same_population_path_law
-- name    : Kyprianou.Ch10.Grey.equal_markov_transitions_give_same_population_path_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T00:11:37.862982+00:00
-- url     : https://prove2.me/theorems/6e6d19de-8a36-5b1d-93c0-cb4529ab59bf
-- title:
--   Equal Markov population transitions give the same entire path law
-- statement:
--   Order every finite set of observation times by successively appending the greatest time. The common transition kernel and prefix law determine each extension, then the projective limit identifies the path law.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Data.Finset.Max

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.equal_markov_transitions_give_same_population_path_law {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (Y : CSBPRaw Ω₁) (Z : CSBPRaw Ω₂)
    (hBY : HasBranching Y) (hBZ : HasBranching Z)
    (hMY : HasPathMarkov Y) (hMZ : HasPathMarkov Z)
    (hK : ∀ t : Time, extendedTransition Y t = extendedTransition Z t)
    (x : Time) :
    (Y.law x).map (fun w t => Y.process t w) = (Z.law x).map (fun w t => Z.process t w) := by sorry
