-- Prove2me | Theorems.hex_da.hex_ba.Thm_GlobalTheory_LineNorm_Covol_det_eq
-- name    : GlobalTheory.LineNorm.Covol.det_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:42:04.419126+00:00
-- url     : https://prove2.me/theorems/daba39ad-ce69-5454-b1be-e9beeac817cf
-- title:
--   Covol: det eq
-- statement:
--   The Covol construction uses the det eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuccessiveMinimaPositiveNorms.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SuccessiveMinimaPositiveNorms.lean#L38-L58

import Mathlib
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFlagFrame
import Definitions.hex_5c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SInfMulNormPlk
import Definitions.hex_df.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SuccessiveMinimaPositiveNorms
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_c9.hex_ca.Thm_GlobalTheory_LiftsToDetOne_det_eq
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.LineNorm.Covol.det_eq {C : Type} [Field C] {J : Type} {n : ℕ}
    (u : Matrix J (Fin n) C) (b : Matrix (Fin n) (Fin n) C) (hb : b.BlockTriangular id)
    {k : ℕ} (hk : k ≤ n) (σ : Fin k → J) :
    ((u * b).submatrix σ (Fin.castLE hk)).det =
      (u.submatrix σ (Fin.castLE hk)).det * ∏ l : Fin k, b (Fin.castLE hk l) (Fin.castLE hk l) := by sorry
