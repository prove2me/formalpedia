-- Prove2me | Theorems.hex_59.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_wpBridge
-- name    : Formalism.L2.Th1.E.AnaSysW.wpBridge
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:16:18.524253+00:00
-- url     : https://prove2.me/theorems/59dbb51c-a80c-5f50-9da4-0ad7944b3c4e
-- title:
--   Ana Sys W: wp Bridge
-- statement:
--   The Ana Sys W construction uses the wp Bridge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L304-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/AnaSysW.lean#L304-L308

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_11.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_ShiftPtsInt
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Th1_E_AnaSys_wpBridge
import Theorems.hex_a1.hex_dc.Thm_Formalism_L2_Th1_E_wpBridge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AnaSysW
open Formalism.L2.Th1
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l ι W}
variable (l ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}
variable (l L ι W)
variable {l L ι W}

theorem Formalism.L2.Th1.E.AnaSysW.wpBridge (hU : Unif l L ι W) :
    A.wpReg W = PowerSeries.map (ι : ℂ →+* ℂ_[l]) (F.pSeries L) := by sorry
