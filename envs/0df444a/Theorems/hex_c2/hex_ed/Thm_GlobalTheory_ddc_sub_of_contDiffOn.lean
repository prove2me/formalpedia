-- Prove2me | Theorems.hex_c2.hex_ed.Thm_GlobalTheory_ddc_sub_of_contDiffOn
-- name    : GlobalTheory.ddc_sub_of_contDiffOn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:43.066607+00:00
-- url     : https://prove2.me/theorems/c2ed8f35-9b67-5bdd-b9b8-d80e86c1cd77
-- title:
--   Global Theory: ddc sub of cont Diff On
-- statement:
--   The Global Theory construction uses the ddc sub of cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcSubOfContDiffOn.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcSubOfContDiffOn.lean#L8-L33

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcSubOfContDiffOn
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
open GlobalTheory

theorem GlobalTheory.ddc_sub_of_contDiffOn : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set (Pt E g)} (u₁ u₂ : Pt E g → ℝ), IsOpen U → ContDiffOn ℝ 2 u₁ U →
    ContDiffOn ℝ 2 u₂ U → ∀ P ∈ U, ∀ v w : Pt E g,
      ddc (fun Q => u₁ Q - u₂ Q) P v w = ddc u₁ P v w - ddc u₂ P v w := by sorry
