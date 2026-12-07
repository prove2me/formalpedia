-- Prove2me | Theorems.hex_7b.hex_85.Thm_GlobalTheory_WittBound_quad_mulVec
-- name    : GlobalTheory.WittBound.quad_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:21:33.079154+00:00
-- url     : https://prove2.me/theorems/7b85c28e-238f-5093-af8b-386cc34eb7ae
-- title:
--   Witt Bound: quad mul Vec
-- statement:
--   The Witt Bound construction uses the quad mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittRankLeSkewSignature.lean#L8-L13

import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_72.hex_02.Thm_GlobalTheory_SplitHecke_IntM_transpose

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.WittBound
open Matrix

theorem GlobalTheory.WittBound.quad_mulVec {n k : Type} [Fintype n] [Fintype k] (M : Matrix n n ℂ) (P : Matrix n k ℂ) (x : k → ℂ) :
    (P *ᵥ x) ⬝ᵥ (M *ᵥ star (P *ᵥ x)) = x ⬝ᵥ ((P.transpose * M * P.map star) *ᵥ star x) := by sorry
