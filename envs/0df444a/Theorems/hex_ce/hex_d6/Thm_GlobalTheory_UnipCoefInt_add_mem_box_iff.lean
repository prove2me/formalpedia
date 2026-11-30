-- Prove2me | Theorems.hex_ce.hex_d6.Thm_GlobalTheory_UnipCoefInt_add_mem_box_iff
-- name    : GlobalTheory.UnipCoefInt.add_mem_box_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:16:45.338592+00:00
-- url     : https://prove2.me/theorems/ced61b80-bc6f-5162-b63f-3814ec15861c
-- title:
--   Unip Coef Int: add mem box iff
-- statement:
--   The Unip Coef Int construction uses the add mem box iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalCoefficientCoinvariantEq.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalCoefficientCoinvariantEq.lean#L34-L42

import Mathlib
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_8b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnipotentRadicalCoefficientCoinvariantEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel GlobalTheory.SplitWeil GlobalTheory.StepData
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.UnipCoefInt
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.UnipCoefInt.add_mem_box_iff {a b : ℕ} {s : kˣ} {X Y : Fin a → Fin b → k} (hY : Y ∈ box a b s) :
    X + Y ∈ box a b s ↔ X ∈ box a b s := by sorry
