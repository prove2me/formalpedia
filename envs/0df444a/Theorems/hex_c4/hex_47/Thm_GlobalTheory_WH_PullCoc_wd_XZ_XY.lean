-- Prove2me | Theorems.hex_c4.hex_47.Thm_GlobalTheory_WH_PullCoc_wd_XZ_XY
-- name    : GlobalTheory.WH.PullCoc.wd_XZ_XY
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:48:55.658878+00:00
-- url     : https://prove2.me/theorems/c4472025-13b9-5f95-a464-a455725ba4cd
-- title:
--   Pull Coc: wd XZ XY
-- statement:
--   The Pull Coc construction uses the wd XZ XY property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L288-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L288-L293

import Mathlib
import Definitions.hex_1d.hex_6b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsCanFam
import Definitions.hex_5d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.WH GlobalTheory.PD GlobalTheory.W1 GlobalTheory.CechDR KaehlerDifferential
open scoped TensorProduct
open GlobalTheory GlobalTheory.WH GlobalTheory.WH.PullCoc
variable {F K K' : Type} [Field F] [Field K] [Field K'] [Algebra ℂ F] [Algebra ℂ K] [Algebra ℂ K'] [Algebra F K]
  [IsScalarTower ℂ F K] [Algebra K K'] [IsScalarTower ℂ K K'] [Algebra F K'] [IsScalarTower F K K'] [IsScalarTower ℂ F K']
  {d : ℕ} (x : Fin (d + 1) → F)

theorem GlobalTheory.WH.PullCoc.wd_XZ_XY (j2 : K →ₐ[ℂ] K') :
    LinearMap.compLeft (gY j2) (Finset (Fin (d + 1))) ∘ₗ wd (XZ F K x) =
      wd (XY x) ∘ₗ LinearMap.compLeft (gY j2) (Finset (Fin (d + 1))) := by sorry
