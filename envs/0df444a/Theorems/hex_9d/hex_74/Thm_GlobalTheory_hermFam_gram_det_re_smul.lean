-- Prove2me | Theorems.hex_9d.hex_74.Thm_GlobalTheory_hermFam_gram_det_re_smul
-- name    : GlobalTheory.hermFam_gram_det_re_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:27:31.432185+00:00
-- url     : https://prove2.me/theorems/9d740ae8-c94c-4e60-b6d1-1afec3cfb997
-- title:
--   Global Theory: herm Fam gram det re smul
-- statement:
--   The Global Theory construction uses the herm Fam gram det re smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetScaleVectors.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetScaleVectors.lean#L12-L27

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_92.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory

theorem GlobalTheory.hermFam_gram_det_re_smul {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → V) (d : Fin n → K) :
    (h.gram σ (fun j => d j • v j)).det.re = (∏ j, ‖σ (d j)‖ ^ 2) * (h.gram σ v).det.re := by sorry
