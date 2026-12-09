-- Prove2me | Theorems.hex_51.hex_ef.Thm_GlobalTheory_LevPullModel_lift_unique
-- name    : GlobalTheory.LevPullModel.lift_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T17:50:33.813986+00:00
-- url     : https://prove2.me/theorems/51efaa82-67b2-5185-a0b4-52f53766f493
-- title:
--   Lev Pull Model: lift unique
-- statement:
--   The Lev Pull Model construction uses the lift unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPullOfMoveInv.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsPullOfMoveInv.lean#L104-L105

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_fd.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolSub0LeSpanRaw
import Definitions.hex_01.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSecOfMoveInv
import Definitions.hex_ab.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegers
import Definitions.hex_9f.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsPullOfMoveInv
import Theorems.hex_ab.hex_79.Thm_GlobalTheory_CMNormIdentity_lift_unique
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_9d.hex_a6.Thm_GlobalTheory_SharpPeriods_lift_unique
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ec.hex_80.Thm_GlobalTheory_UU_BiLift_lift_unique
import Theorems.hex_61.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_lift_unique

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
open GlobalTheory GlobalTheory.LevPullModel
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LevPull
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.LevPullModel.lift_unique {lift lift' : Gam Dw l → Dw.La →ₗ[𝓞 E] Dw.La} (h : IsLift lift) (h' : IsLift lift') (γ : Gam Dw l) :
    CongMod l.Mb (lift γ) (lift' γ) := by sorry
