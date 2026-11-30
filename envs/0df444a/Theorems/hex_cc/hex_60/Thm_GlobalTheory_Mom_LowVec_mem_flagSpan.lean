-- Prove2me | Theorems.hex_cc.hex_60.Thm_GlobalTheory_Mom_LowVec_mem_flagSpan
-- name    : GlobalTheory.Mom.LowVec.mem_flagSpan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:08:27.971453+00:00
-- url     : https://prove2.me/theorems/cc602e15-1b3e-5be4-a689-8a55f9c5d084
-- title:
--   Low Vec: mem flag Span
-- statement:
--   The Low Vec construction uses the mem flag Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCParamOfSetup.lean#L17-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsHCParamOfSetup.lean#L17-L38

import Mathlib
import Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom GlobalTheory.Mom.LowVec
variable {k r : ℕ}

theorem GlobalTheory.Mom.LowVec.mem_flagSpan {a : Fin (r + 1)} {y : Fin (2 * r + k + 1) → ℂ} :
    y ∈ flagSpan k r a ↔ ∀ i : Fin (2 * r + k + 1), a.val ≤ i.val → y i = 0 := by sorry
