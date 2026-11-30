-- Prove2me | Theorems.hex_75.hex_6d.Thm_CrystallineSemistableComparison_Onto_la_kill
-- name    : CrystallineSemistableComparison.Onto.la_kill
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:42.817828+00:00
-- url     : https://prove2.me/theorems/756d66a3-50d6-4713-b8a3-cf544c24d3ec
-- title:
--   Onto: la kill
-- statement:
--   The Onto construction uses the la kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/SumCoordBasisDual.lean#L5-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/SumCoordBasisDual.lean#L5-L25

import Mathlib
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto

theorem CrystallineSemistableComparison.Onto.la_kill {K V U W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (g : U →ₗ[K] W) (Θ : Module.Dual K V) (h : ∀ C u, f C = g u → Θ C = 0) : ∃ φ : Module.Dual K W, φ ∘ₗ f = Θ ∧ φ ∘ₗ g = 0 := by sorry
