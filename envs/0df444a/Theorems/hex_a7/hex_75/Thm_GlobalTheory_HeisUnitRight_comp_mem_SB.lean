-- Prove2me | Theorems.hex_a7.hex_75.Thm_GlobalTheory_HeisUnitRight_comp_mem_SB
-- name    : GlobalTheory.HeisUnitRight.comp_mem_SB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:36:36.645501+00:00
-- url     : https://prove2.me/theorems/a775345c-baf0-4f1a-8f57-486684d75677
-- title:
--   Heis Unit Right: comp mem SB
-- statement:
--   The Heis Unit Right construction uses the comp mem SB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartz.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilMatrixTransportSchwartz.lean#L25-L27

import Mathlib
import Definitions.hex_e4.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsWeilCharacterDetEqAbsDetPowStatement
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_5e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilMatrixTransportSchwartz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.HeisUnitRight

theorem GlobalTheory.HeisUnitRight.comp_mem_SB {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {f : Y → ℂ}
    (hf : f ∈ GlobalTheory.WeilM.SB Y) : f ∘ e ∈ GlobalTheory.WeilM.SB X := by sorry
