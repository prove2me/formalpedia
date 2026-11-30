-- Prove2me | Theorems.hex_ca.hex_f1.Thm_GlobalTheory_RootEx_UnfoldShape_act_mul
-- name    : GlobalTheory.RootEx.UnfoldShape.act_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T10:27:42.771457+00:00
-- url     : https://prove2.me/theorems/caf19911-9fb0-5d9c-8aae-fc810adc55e6
-- title:
--   Unfold Shape: act mul
-- statement:
--   The Unfold Shape construction uses the act mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScaledBasisMemChainLattice.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScaledBasisMemChainLattice.lean#L53-L56

import Mathlib
import Definitions.hex_ab.hex_df.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentTerms
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_95.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentRadicalBasic
import Definitions.hex_45.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledBasisMemChainLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.RootEx GlobalTheory.RootEx.UnfoldShape
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms
variable {k : Type} [Field k] [ValuativeRel k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open MeasureTheory ValuativeRel Matrix
open scoped Pointwise
variable {k : Type} [Field k] [ValuativeRel k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.RootEx.UnfoldShape.act_mul (g h : GL ι k) (M : Submodule 𝒪[k] (ι → k)) :
    _root_.GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms.act (g * h) M = _root_.GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms.act g (_root_.GlobalTheory.IndefiniteRowSideFullHecke.ExponentTerms.act h M) := by sorry
