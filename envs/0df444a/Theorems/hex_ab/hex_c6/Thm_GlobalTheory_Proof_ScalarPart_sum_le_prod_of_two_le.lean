-- Prove2me | Theorems.hex_ab.hex_c6.Thm_GlobalTheory_Proof_ScalarPart_sum_le_prod_of_two_le
-- name    : GlobalTheory.Proof.ScalarPart.sum_le_prod_of_two_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:56:37.40383+00:00
-- url     : https://prove2.me/theorems/abc69f44-b731-4220-8d92-1451a70a02c2
-- title:
--   Scalar Part: sum le prod of two le
-- statement:
--   The Scalar Part construction uses the sum le prod of two le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarBoundsOfNormLeOne.lean#L7-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarBoundsOfNormLeOne.lean#L7-L21

import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_53.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarBoundsOfNormLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ScalarPart

theorem GlobalTheory.Proof.ScalarPart.sum_le_prod_of_two_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 2 ≤ x i) : ∑ i ∈ s, x i ≤ ∏ i ∈ s, x i := by sorry
