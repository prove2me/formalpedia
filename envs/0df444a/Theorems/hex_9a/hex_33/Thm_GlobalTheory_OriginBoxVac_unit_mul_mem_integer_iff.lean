-- Prove2me | Theorems.hex_9a.hex_33.Thm_GlobalTheory_OriginBoxVac_unit_mul_mem_integer_iff
-- name    : GlobalTheory.OriginBoxVac.unit_mul_mem_integer_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:08:58.676256+00:00
-- url     : https://prove2.me/theorems/9a330a31-b9ea-5cba-b34e-162a191226a9
-- title:
--   Origin Box Vac: unit mul mem integer iff
-- statement:
--   The Origin Box Vac construction uses the unit mul mem integer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorMoveArgsOriginEqBoxIndicator.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndicatorMoveArgsOriginEqBoxIndicator.lean#L12-L16

import Mathlib
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorUniformizerExponent
import Definitions.hex_f7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorMoveArgsOriginEqBoxIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
open GlobalTheory.OriginBox GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
noncomputable section
open GlobalTheory GlobalTheory.OriginBoxVac
variable {k : Type} [Field k] [ValuativeRel k]

theorem GlobalTheory.OriginBoxVac.unit_mul_mem_integer_iff (u : kˣ) (x : k) :
    (u : k) * x ∈ 𝒪[k] ↔ valuation k x ≤ valuation k ((u⁻¹ : kˣ) : k) := by sorry
