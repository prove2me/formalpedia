-- Prove2me | Theorems.hex_83.hex_29.Thm_GlobalTheory_ultrametric_sum_le
-- name    : GlobalTheory.ultrametric_sum_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:43:07.171049+00:00
-- url     : https://prove2.me/theorems/832928d6-cee7-4913-86ab-9d523ef31165
-- title:
--   Global Theory: ultrametric sum le
-- statement:
--   The Global Theory construction uses the ultrametric sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UltrametricRootLe.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UltrametricRootLe.lean#L7-L16

import Mathlib
import Definitions.hex_f8.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UltrametricRootLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.ultrametric_sum_le {K : Type} [Field K] (w : AbsoluteValue K ℝ)
    (hw : ∀ x y, w (x + y) ≤ max (w x) (w y)) {ι : Type*} (s : Finset ι) (f : ι → K)
    (C : ℝ) (hC : 0 ≤ C) : (∀ i ∈ s, w (f i) ≤ C) → w (∑ i ∈ s, f i) ≤ C := by sorry
