-- Prove2me | Theorems.hex_cd.hex_a7.Thm_GlobalTheory_ElementarySymmetricNormBound_norm_le_of_esymm
-- name    : GlobalTheory.ElementarySymmetricNormBound.norm_le_of_esymm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:54:22.538894+00:00
-- url     : https://prove2.me/theorems/cda79f67-c262-4288-8aa9-07f0cc1b402d
-- title:
--   Elementary Symmetric Norm Bound: norm le of esymm
-- statement:
--   The Elementary Symmetric Norm Bound construction uses the norm le of esymm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUnitLeOfEsymm.lean#L18-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormUnitLeOfEsymm.lean#L18-L56

import Mathlib
import Definitions.hex_e4.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormUnitLeOfEsymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ElementarySymmetricNormBound
open Polynomial

theorem GlobalTheory.ElementarySymmetricNormBound.norm_le_of_esymm (s : Multiset ℂ) (M : ℝ) (hM : 1 ≤ M)
    (h : ∀ j, 1 ≤ j → j ≤ Multiset.card s → ‖s.esymm j‖ ≤ M) (x : ℂ) (hx : x ∈ s) :
    ‖x‖ ≤ (Multiset.card s : ℝ) * M := by sorry
