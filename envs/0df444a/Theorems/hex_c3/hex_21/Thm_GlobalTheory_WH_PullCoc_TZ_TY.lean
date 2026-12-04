-- Prove2me | Theorems.hex_c3.hex_21.Thm_GlobalTheory_WH_PullCoc_TZ_TY
-- name    : GlobalTheory.WH.PullCoc.TZ_TY
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T05:49:17.422484+00:00
-- url     : https://prove2.me/theorems/c3212e85-6855-586e-871e-70f377cb07df
-- title:
--   Pull Coc: TZ TY
-- statement:
--   The Pull Coc construction uses the TZ TY property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L259-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L259-L274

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

theorem GlobalTheory.WH.PullCoc.TZ_TY (hK : IsFinCover ℂ K x) (j2 : K →ₐ[ℂ] K') {κ : Type} [LinearOrder κ] (p1 p2 : κ → Fin (d + 1)) (a : ℕ)
    (q : ℤ) (s : Finset ((Fin (d + 1) ⊕ₗ Fin (d + 1)) ⊕ₗ κ)) (f : Finset (Fin (d + 1)) → DR ℂ K ⊗[ℂ] DR ℂ K)
    (hf : f ∈ TZ F K x p1 p2 a q s) : (fun U => gY j2 (f U)) ∈ TY x p1 p2 j2 q s := by sorry
