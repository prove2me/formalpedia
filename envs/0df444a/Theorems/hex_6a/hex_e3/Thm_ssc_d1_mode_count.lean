-- Prove2me | Theorems.hex_6a.hex_e3.Thm_ssc_d1_mode_count
-- name    : ssc_d1_mode_count
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:21.276591+00:00
-- url     : https://prove2.me/theorems/6ae34f98-2f99-5e15-b211-494e9a2d4062
-- title:
--   The number of admissible mode tuples grows as exp of the square root of multiplicity times precision
-- statement:
--   If there are at most g variables of each positive integer weight, the number of nonnegative exponent tuples of total weight at most p is at most the exponential of an absolute constant times the square root of gp. The proof bounds a product of generating functions and optimizes the tuning parameter. This is the counting estimate behind the contraction recursion.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Section D.4.5, number of feasible crossing-mode exponent tuples. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem ssc_d1_mode_count {ι : Type} [Fintype ι] (n g p : ℕ) (hg : 0 < g) (hp : 0 < p)
    (weight : ι → Fin n) (modes : Finset (ι → Fin (p+1)))
    (multiplicity : ∀ j, (Finset.univ.filter (fun i => weight i = j)).card ≤ g)
    (budget : ∀ β ∈ modes, Finset.univ.sum (fun i => ((weight i).val+1)*(β i).val) ≤ p) :
    (modes.card : ℝ) ≤ Real.exp ((1 + ∑' h : ℕ, 1/((h:ℝ)+1)^2) * Real.sqrt ((g:ℝ)*p)) := by sorry
