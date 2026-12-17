-- Prove2me | Theorems.hex_7d.hex_6f.Thm_GlobalTheory_WholeFlag_Glue_minorAt_mul_upperTriangular
-- name    : GlobalTheory.WholeFlag.Glue.minorAt_mul_upperTriangular
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:21:10.918677+00:00
-- url     : https://prove2.me/theorems/7d6fa25f-d374-5b1f-b87a-444c026f713c
-- title:
--   Glue: minor At mul upper Triangular
-- statement:
--   The Glue construction uses the minor At mul upper Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorAtMulUpperTriangular.lean#L10-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorAtMulUpperTriangular.lean#L10-L40

import Mathlib
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_a0.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulUpperTriangular
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
open GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
open GlobalTheory GlobalTheory.WholeFlag GlobalTheory.WholeFlag.Glue

theorem GlobalTheory.WholeFlag.Glue.minorAt_mul_upperTriangular {K : Type} [Field K] {n g : ℕ} (R : Matrix (Fin n) (Fin g) K)
    (T : Matrix (Fin g) (Fin g) K) (hT : T.BlockTriangular id) (k : ℕ) (hk : k ≤ g) (σ : Fin k → Fin n) :
    minorAt (R * T) k hk σ = minorAt R k hk σ * ∏ i : Fin k, T (Fin.castLE hk i) (Fin.castLE hk i) := by sorry
