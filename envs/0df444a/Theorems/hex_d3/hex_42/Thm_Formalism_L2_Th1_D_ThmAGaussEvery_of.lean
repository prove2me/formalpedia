-- Prove2me | Theorems.hex_d3.hex_42.Thm_Formalism_L2_Th1_D_ThmAGaussEvery_of
-- name    : Formalism.L2.Th1.D.ThmAGaussEvery_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:42:50.074124+00:00
-- url     : https://prove2.me/theorems/d34228cc-cd79-5086-ac32-2838f43898f2
-- title:
--   D: Thm AGauss Every of
-- statement:
--   The D construction uses the Thm AGauss Every of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussEveryOf.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussEveryOf.lean#L13-L17

import Definitions.hex_f3.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_OneLetterGaussEvery
import Definitions.hex_df.hex_f1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussFinalOf
import Definitions.hex_21.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NRCMOf
import Definitions.hex_86.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussEveryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D

theorem Formalism.L2.Th1.D.ThmAGaussEvery_of (hNR : Formalism.L2.Th1.CM.CM4 → NRCM) : ThmAGaussEvery := by sorry
