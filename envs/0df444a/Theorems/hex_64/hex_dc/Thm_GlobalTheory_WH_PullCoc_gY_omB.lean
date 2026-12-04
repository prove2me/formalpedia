-- Prove2me | Theorems.hex_64.hex_dc.Thm_GlobalTheory_WH_PullCoc_gY_omB
-- name    : GlobalTheory.WH.PullCoc.gY_omB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:14.803212+00:00
-- url     : https://prove2.me/theorems/64dceb35-36e8-59df-8b12-f570660fdeb3
-- title:
--   Pull Coc: g Y om B
-- statement:
--   The Pull Coc construction uses the g Y om B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L189-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L189-L214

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

theorem GlobalTheory.WH.PullCoc.gY_omB (j2 : K →ₐ[ℂ] K') (I J : Finset (Fin (d + 1))) (p q : ℕ) (m : DR ℂ K)
    (hm : m ∈ omB ℂ K (rB ℂ K x I) p) (n : DR ℂ K) (hn : n ∈ omB ℂ K (rB ℂ K x J) q) :
    gY j2 (m ⊗ₜ n) ∈ omB ℂ K' (RY x j2 I J) (p + q) := by sorry
