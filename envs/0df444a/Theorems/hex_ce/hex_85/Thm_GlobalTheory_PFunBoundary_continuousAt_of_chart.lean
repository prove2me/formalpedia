-- Prove2me | Theorems.hex_ce.hex_85.Thm_GlobalTheory_PFunBoundary_continuousAt_of_chart
-- name    : GlobalTheory.PFunBoundary.continuousAt_of_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:48:58.959961+00:00
-- url     : https://prove2.me/theorems/ce85cdb1-3e8e-469f-8e0e-54536fc67d16
-- title:
--   PFun Boundary: continuous At of chart
-- statement:
--   The PFun Boundary construction uses the continuous At of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySublevelClosureComplement.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySublevelClosureComplement.lean#L11-L17

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fa.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySublevelClosureComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.PFunBoundary
open Filter Topology

theorem GlobalTheory.PFunBoundary.continuousAt_of_chart {e : ℕ} {X : Type} [TopologicalSpace X] {β : Type*}
    [TopologicalSpace β] (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {x : X} (hx : x ∈ ψ.source)
    (f : X → β) (h : ContinuousAt (f ∘ ψ.symm) (ψ x)) : ContinuousAt f x := by sorry
