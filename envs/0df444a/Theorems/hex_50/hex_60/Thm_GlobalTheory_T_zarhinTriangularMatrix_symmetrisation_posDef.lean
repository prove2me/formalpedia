-- Prove2me | Theorems.hex_50.hex_60.Thm_GlobalTheory_T_zarhinTriangularMatrix_symmetrisation_posDef
-- name    : GlobalTheory.T.zarhinTriangularMatrix_symmetrisation_posDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:08:06.134506+00:00
-- url     : https://prove2.me/theorems/50602940-f3dc-557a-b0cf-a0c7b0f55bd5
-- title:
--   T: zarhin Triangular Matrix symmetrisation pos Def
-- statement:
--   The T construction uses the zarhin Triangular Matrix symmetrisation pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinTriangularMatrixSymmetrisationPosDefStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinTriangularMatrixSymmetrisationPosDefStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTriangularMatrixSymmetrisationPosDef
import Definitions.hex_e6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZphiPowPr
import Definitions.hex_6d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinTriangularMatrixSymmetrisationPosDefStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.zarhinTriangularMatrix_symmetrisation_posDef : ∀ (d : ℕ), 0 < d → ((GlobalTheory.ZarhinFam.zW d + (GlobalTheory.ZarhinFam.zW d).transpose).map (Int.cast : ℤ → ℝ)).PosDef := by sorry
