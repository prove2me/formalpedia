-- Prove2me | Theorems.hex_d5.hex_76.Thm_GlobalTheory_PosDom_exists_formBoundedBy
-- name    : GlobalTheory.PosDom.exists_formBoundedBy
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:11:31.688824+00:00
-- url     : https://prove2.me/theorems/d576134f-72ab-45d2-ad3b-b2720aa65770
-- title:
--   Pos Dom: exists form Bounded By
-- statement:
--   The Pos Dom construction uses the exists form Bounded By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositive.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PotentialsBoundedByPositive.lean#L57-L65

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_d8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PosDom.exists_formBoundedBy (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (At : FinHolAtlas e X) (α : LocPot X) (m : ℕ) (Λ : Fin m → LocPot X) (hα : IsPotential At α)
    (hpos : IsPosPot At α) (hΛ : ∀ i, IsPotential At (Λ i)) :
    ∃ K : Fin m → ℝ, ∀ i, 0 ≤ K i ∧ GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions.FormBoundedBy At α (Λ i) (K i) := by sorry
