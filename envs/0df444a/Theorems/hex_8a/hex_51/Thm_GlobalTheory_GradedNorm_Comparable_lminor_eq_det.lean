-- Prove2me | Theorems.hex_8a.hex_51.Thm_GlobalTheory_GradedNorm_Comparable_lminor_eq_det
-- name    : GlobalTheory.GradedNorm.Comparable.lminor_eq_det
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:22:36.968987+00:00
-- url     : https://prove2.me/theorems/8a514c36-71ef-5441-9c33-4cf5949065e9
-- title:
--   Comparable: lminor eq det
-- statement:
--   The Comparable construction uses the lminor eq det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogGradedNormLeOfComparable.lean#L10-L16

import Mathlib
import Definitions.hex_59.hex_01.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DualGramInterpGram
import Definitions.hex_96.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparableHermitianFormsDetBounds
import Definitions.hex_b1.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogGradedNormLeOfComparable
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.GradedNorm GlobalTheory.GradedNorm.Comparable
open Matrix ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.GradedNorm.Comparable.lminor_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (k : Fin (n + 1)) :
    lminor M k = (((1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (Fin.castLE (Nat.le_of_lt_succ k.isLt)))ᴴ * M *
      (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id (Fin.castLE (Nat.le_of_lt_succ k.isLt))).det := by sorry
