-- Prove2me | Theorems.hex_8f.hex_28.Thm_GlobalTheory_StableRange_exists_injective_add_comp
-- name    : GlobalTheory.StableRange.exists_injective_add_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:19:52.072632+00:00
-- url     : https://prove2.me/theorems/8f287b7b-1f17-5a09-b172-06db18a52a8b
-- title:
--   Stable Range: exists injective add comp
-- statement:
--   The Stable Range construction uses the exists injective add comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnimodularCompletion.lean#L15-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnimodularCompletion.lean#L15-L53

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_9f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnimodularCompletion
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
open Classical
noncomputable section
open GlobalTheory GlobalTheory.StableRange
open LinearMap Module

theorem GlobalTheory.StableRange.exists_injective_add_comp {κ V : Type} [Field κ] [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]
    (f g : V →ₗ[κ] V) (h : range f ⊔ range g = ⊤) : ∃ t : V →ₗ[κ] V, Function.Injective (f + g ∘ₗ t) := by sorry
