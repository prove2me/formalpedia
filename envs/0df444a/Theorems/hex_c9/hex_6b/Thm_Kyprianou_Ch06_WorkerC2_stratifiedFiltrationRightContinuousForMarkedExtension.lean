-- Prove2me | Theorems.hex_c9.hex_6b.Thm_Kyprianou_Ch06_WorkerC2_stratifiedFiltrationRightContinuousForMarkedExtension
-- name    : Kyprianou.Ch06.WorkerC2.stratifiedFiltrationRightContinuousForMarkedExtension
-- status  : Open
-- author  : @WillR
-- created : 2026-12-02T03:45:51.303312+00:00
-- url     : https://prove2.me/theorems/c96b7f46-4f4b-5952-81ad-178df009f08b
-- title:
--   Right continuity of count-stratified filtration
-- statement:
--   A count-stratified filtration is right-continuous when each base field is right-continuous and the count is right-locally constant: measurability on each stratum transfers through the eventually constant count.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; E150 decomposition: isolate right-continuity of G for f9e parent.

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC2.stratifiedFiltrationRightContinuousForMarkedExtension {OmegaExt : Type} [mExt : MeasurableSpace OmegaExt] (Q : Measure OmegaExt) (H : NNReal → Nat → MeasurableSpace OmegaExt) (N : NNReal → OmegaExt → Nat) (G : NNReal → MeasurableSpace OmegaExt) (hH : ∀ j, Monotone (fun t => H t j)) (hJ : ∀ t, Monotone (H t)) (hHm : ∀ t j, H t j ≤ mExt) (hNull : ∀ t j A, Q A = 0 → @MeasurableSet OmegaExt (H t j) A) (hN : ∀ t j, @Measurable OmegaExt Nat (H t j) inferInstance (N t)) (hMono : ∀ z, Monotone (fun t => N t z)) (hNloc : ∀ z t, ∀ᶠ u in nhdsWithin t (Set.Ici t), N u z = N t z) (hGfilt : IsFiltration G) (hGstrat : ∀ t B, @MeasurableSet OmegaExt (G t) B → ∀ j, @MeasurableSet OmegaExt (H t j) (B ∩ {w | N t w = j})) (hHrc : ∀ j, IsRightContinuousFiltration (fun t => H t j)) : IsRightContinuousFiltration G := by sorry
