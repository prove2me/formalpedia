-- Prove2me | Theorems.hex_ba.hex_eb.Thm_GlobalTheory_WH_PullCoc_wd_comp
-- name    : GlobalTheory.WH.PullCoc.wd_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:51:00.263471+00:00
-- url     : https://prove2.me/theorems/baebc795-ad9e-5846-9646-f88bc5f509c0
-- title:
--   Pull Coc: wd comp
-- statement:
--   The Pull Coc construction uses the wd comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L18-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/DeRhamPullbackAlongSecondMapSmulIotaMultiKaehler.lean#L18-L25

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
variable {k : Type} [Field k] {ι : Type} [LinearOrder ι] {E E' : Type} [AddCommGroup E] [Module k E]
  [AddCommGroup E'] [Module k E']

theorem GlobalTheory.WH.PullCoc.wd_comp (φ : E →ₗ[k] E') (w : ι → Module.End k E) (w' : ι → Module.End k E')
    (h : ∀ i, φ ∘ₗ w i = w' i ∘ₗ φ) (c : Finset ι → E) :
    (fun t => φ (wd w c t)) = wd w' (fun t => φ (c t)) := by sorry
