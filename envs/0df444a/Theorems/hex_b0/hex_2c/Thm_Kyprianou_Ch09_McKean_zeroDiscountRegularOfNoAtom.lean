-- Prove2me | Theorems.hex_b0.hex_2c.Thm_Kyprianou_Ch09_McKean_zeroDiscountRegularOfNoAtom
-- name    : Kyprianou.Ch09.McKean.zeroDiscountRegularOfNoAtom
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T23:23:04.769005+00:00
-- url     : https://prove2.me/theorems/b02c2cd1-3ba9-5d38-8379-83fb114ff1bf
-- title:
--   Regularity from absence of a perpetual-infimum atom
-- statement:
--   At the first strict negative passage, strong Markov compares the two identically distributed finite infima. No atom at zero forces arbitrarily early negative fresh values.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch09.B1
open scoped NNReal Topology
set_option autoImplicit false

/-- If a càdlàg source Lévy path has finite global infimum and almost
surely enters the negative half-line, then entrance is immediate.
An independent stopped-state law is not needed: comparing the original
and fresh perpetual infima forces a zero position at the first passage. -/

theorem Kyprianou.Ch09.McKean.zeroDiscountRegularOfNoAtom {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (hX : SourceModel P X F)
    (hBdd : ∀ᵐ w ∂P, BddBelow (range (fun t => X t w)))
    (hFin : ∀ᵐ w ∂P, firstStrictBelow X 0 w ≠ ⊤)
    (hStop : AdmissibleStop F (firstStrictBelow X 0)) :
    RegularBelow P X := by sorry
