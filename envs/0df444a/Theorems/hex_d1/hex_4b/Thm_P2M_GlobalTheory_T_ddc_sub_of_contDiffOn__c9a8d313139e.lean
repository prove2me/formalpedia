-- Prove2me | Theorems.hex_d1.hex_4b.Thm_P2M_GlobalTheory_T_ddc_sub_of_contDiffOn__c9a8d313139e
-- name    : P2M_GlobalTheory_T_ddc_sub_of_contDiffOn__c9a8d313139e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:55:58.484949+00:00
-- url     : https://prove2.me/theorems/d14b8524-1105-4ff7-be09-0bbd536babed
-- title:
--   P2 M Global Theory T ddc sub of cont Diff On  c9a8d313139e: P2 M Global Theory T ddc sub of cont Diff On  c9a8d313139e
-- statement:
--   The P2 M Global Theory T ddc sub of cont Diff On  c9a8d313139e construction uses the P2 M Global Theory T ddc sub of cont Diff On  c9a8d313139e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcSubOfContDiffOnStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcSubOfContDiffOnStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOn
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_fd.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_ddc_sub_of_contDiffOn__c9a8d313139e : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set (Pt E g)} (u₁ u₂ : Pt E g → ℝ), IsOpen U → ContDiffOn ℝ 2 u₁ U → ContDiffOn ℝ 2 u₂ U → ∀ P ∈ U, ∀ v w : Pt E g, ddc (fun Q => u₁ Q - u₂ Q) P v w = ddc u₁ P v w - ddc u₂ P v w := by sorry

alias «GlobalTheory».«T».«ddc_sub_of_contDiffOn'» := P2M_GlobalTheory_T_ddc_sub_of_contDiffOn__c9a8d313139e
