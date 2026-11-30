-- Prove2me | Theorems.hex_cd.hex_e5.Thm_GlobalTheory_UnipCoefInt_isCompact_box
-- name    : GlobalTheory.UnipCoefInt.isCompact_box
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:16:46.26431+00:00
-- url     : https://prove2.me/theorems/cde5afec-1759-55a0-bb62-b8fd843e3b7a
-- title:
--   Unip Coef Int: is Compact box
-- statement:
--   The Unip Coef Int construction uses the is Compact box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalCoefficientCoinvariantEq.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralUnipotentRadicalCoefficientCoinvariantEq.lean#L24-L25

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

theorem GlobalTheory.UnipCoefInt.isCompact_box (a b : ℕ) (s : kˣ) : IsCompact (box a b s) := by sorry
