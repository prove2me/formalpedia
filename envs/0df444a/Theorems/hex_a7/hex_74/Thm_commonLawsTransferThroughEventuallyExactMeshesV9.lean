-- Prove2me | Theorems.hex_a7.hex_74.Thm_commonLawsTransferThroughEventuallyExactMeshesV9
-- name    : commonLawsTransferThroughEventuallyExactMeshesV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:30:18.688634+00:00
-- url     : https://prove2.me/theorems/a774ac5c-a4f5-5a18-9792-a45da4b78032
-- title:
--   Common mesh laws pass to eventually exact statistics
-- statement:
--   If finite approximations on two probability spaces have equal laws at each step and eventually coincide with their respective exact statistics almost surely, the exact statistics have equal laws.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option autoImplicit false

theorem commonLawsTransferThroughEventuallyExactMeshesV9
    {Ω Ω' V : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace V]
    (P : Measure Ω) (Q : Measure Ω') [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (X : Ω → V) (Y : Ω' → V) (hX : Measurable X) (hY : Measurable Y)
    (Xn : Nat → Ω → V) (Yn : Nat → Ω' → V) (hXn : ∀ n, Measurable (Xn n))
    (hYn : ∀ n, Measurable (Yn n))
    (hXlim : ∀ᵐ w ∂P, ∀ᶠ n in atTop, Xn n w = X w)
    (hYlim : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, Yn n w = Y w)
    (hLaw : ∀ n, Measure.map (Xn n) P = Measure.map (Yn n) Q) :
    Measure.map X P = Measure.map Y Q := by sorry
