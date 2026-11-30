-- Prove2me | Theorems.hex_9f.hex_f7.Thm_GlobalTheory_LeviLogChain_levi_sum_of
-- name    : GlobalTheory.LeviLogChain.levi_sum_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:21:37.644987+00:00
-- url     : https://prove2.me/theorems/9ff738e6-cf5f-4958-a19a-1004d4784e34
-- title:
--   Levi Log Chain: levi sum of
-- statement:
--   The Levi Log Chain construction uses the levi sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L40-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviFormLogPotentialFormula.lean#L40-L51

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}

theorem GlobalTheory.LeviLogChain.levi_sum_of {m : ℕ} (f : Fin m → (Fin e → ℂ) → ℝ) {z : Fin e → ℂ}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) (w : Fin e → ℂ) (s : Finset (Fin m)) :
    ContDiffAt ℝ 2 (fun x => ∑ i ∈ s, f i x) z ∧
      levi (fun x => ∑ i ∈ s, f i x) z w = ∑ i ∈ s, levi (f i) z w := by sorry
