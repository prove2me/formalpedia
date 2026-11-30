-- Prove2me | Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
-- name    : Formalism.LT.LTL.Cong.mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T23:05:30.801875+00:00
-- url     : https://prove2.me/theorems/883a71eb-79f3-493c-9c2f-8b5aaf90664f
-- title:
--   Cong: mul
-- statement:
--   The Cong construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/LTLemma.lean#L221-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/TorsionNormIteration/InverseIntegralClasses/LTLemma.lean#L221-L226

import Definitions.hex_ba.hex_20.Def_Formalism_TorsionNormIteration_LTLemma
import Definitions.hex_34.hex_3e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_InvInt
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_ad.hex_2e.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_LTLemma
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
universe u
open Formalism Formalism.LT Formalism.LT.LTL
open Formalism.G Formalism.G.LogCR Formalism.LT.InvIntP
variable {K : Type u} [NormedField K] [IsUltrametricDist K] {ι : Type*}

theorem Formalism.LT.LTL.Cong.mul {c : K} {A B C D : MvPowerSeries ι K} (h1 : Cong c A B) (h2 : Cong c C D) :
    Cong c (A * C) (B * D) := by sorry
