-- Prove2me | Theorems.hex_75.hex_fb.Thm_GlobalTheory_LineNorm_Covol_sum_prod_mul_minor
-- name    : GlobalTheory.LineNorm.Covol.sum_prod_mul_minor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:43:15.821307+00:00
-- url     : https://prove2.me/theorems/75fb2f7f-689c-5431-9e61-d06233037c42
-- title:
--   Covol: sum prod mul minor
-- statement:
--   The Covol construction uses the sum prod mul minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuccessiveMinimaPositiveNorms.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuccessiveMinimaPositiveNorms.lean#L11-L20

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LineNorm
open GlobalTheory GlobalTheory.LineNorm GlobalTheory.LineNorm.Covol
open Matrix

theorem GlobalTheory.LineNorm.Covol.sum_prod_mul_minor {C : Type} [CommRing C] {g m k : ℕ} (h : Fin k → Fin g → C) (a : Fin m → Fin g → C)
    (hk : k ≤ m) :
    ∑ s : Fin k → Fin g, (∏ i, h i (s i)) * minor a hk s =
      (Matrix.of fun l i => ∑ t, h i t * a (Fin.castLE hk l) t).det := by sorry
