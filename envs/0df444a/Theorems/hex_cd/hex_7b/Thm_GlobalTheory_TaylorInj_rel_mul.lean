-- Prove2me | Theorems.hex_cd.hex_7b.Thm_GlobalTheory_TaylorInj_rel_mul
-- name    : GlobalTheory.TaylorInj.rel_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:11:07.801761+00:00
-- url     : https://prove2.me/theorems/cd7bdd9c-9fef-555d-b517-aaa325b5f511
-- title:
--   Taylor Inj: rel mul
-- statement:
--   The Taylor Inj construction uses the rel mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L66-L79

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_f0.hex_d1.Thm_GlobalTheory_LabelsAgree_rel_mul
import Theorems.hex_37.hex_e3.Thm_GlobalTheory_TwistLabels_rel_mul
import Theorems.hex_ad.hex_bc.Thm_ReciprocityTheory_ChartRestriction_G_Chart_rel_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
variable {σ S : Type} [CommRing S]

theorem GlobalTheory.TaylorInj.rel_mul {a b : ℕ} {F G F' G' : MvPowerSeries σ S} (h : Rel a F G) (h' : Rel b F' G') :
    Rel (a + b) (F * F') (G * G') := by sorry
