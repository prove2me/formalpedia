-- Prove2me | Theorems.hex_99.hex_ab.Thm_GlobalTheory_T_gram_det_scale_vectors
-- name    : GlobalTheory.T.gram_det_scale_vectors
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:33.740814+00:00
-- url     : https://prove2.me/theorems/99abd243-139a-496a-b37e-157b63e3f706
-- title:
--   T: gram det scale vectors
-- statement:
--   The T construction uses the gram det scale vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetScaleVectorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GramDetScaleVectorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_92.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectors
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_0b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetScaleVectorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_det_scale_vectors : ∀ {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V] (h : HermFam K V) (σ : K →+* ℂ) {n : ℕ} (v : Fin n → V) (d : Fin n → K), (h.gram σ (fun j => d j • v j)).det.re = (∏ j, ‖σ (d j)‖ ^ 2) * (h.gram σ v).det.re := by sorry
