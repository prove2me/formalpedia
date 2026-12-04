-- Prove2me | Theorems.hex_af.hex_b8.Thm_GlobalTheory_SobolevBound_derivative_closed_class_bound
-- name    : GlobalTheory.SobolevBound.derivative_closed_class_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:35:24.190136+00:00
-- url     : https://prove2.me/theorems/afb82797-3639-551d-b27b-6c4002c53520
-- title:
--   Sobolev Bound: derivative closed class bound
-- statement:
--   The Sobolev Bound construction uses the derivative closed class bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativeClosedClassBoundedByInverseLeastSize.lean#L116-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DerivativeClosedClassBoundedByInverseLeastSize.lean#L116-L234

import Mathlib
import Definitions.hex_a6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingReindex
import Definitions.hex_bd.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWords
import Definitions.hex_45.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeExistsPosUnique
import Definitions.hex_16.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TruncatedLeastLatticeSizeLipschitzProperties
import Definitions.hex_dd.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativeClosedClassBoundedByInverseLeastSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Deep GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open GlobalTheory GlobalTheory.SobolevBound

theorem GlobalTheory.SobolevBound.derivative_closed_class_bound : ∀ (B : RowsAut), 1 ≤ B.I.n → 1 ≤ B.g → ∃ m : ℕ, ∀ W : Set (B.I.GA → ℂ), (∀ f ∈ W, (∃ F, GlobalTheory.Dec.IsContRep B F f) ∧ (∀ k ∈ B.I.Kg B.g, ∀ y, f (y * (1, k)) = f y) ∧ ∀ (v : InfinitePlace B.I.F) (E : GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.gLie (B.I.ε v)), ∃ f' ∈ W, ∀ y, HasDerivAt (fun t : ℝ => f (y * GlobalTheory.SobolevBound.onePar B (GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.atPlace B v E) t)) (f' y) 0) → ∀ f ∈ W, ∃ C : ℝ, ∀ y, ‖f y‖ ≤ C * (GlobalTheory.Count.tau1 B.I y)⁻¹ ^ m := by sorry
