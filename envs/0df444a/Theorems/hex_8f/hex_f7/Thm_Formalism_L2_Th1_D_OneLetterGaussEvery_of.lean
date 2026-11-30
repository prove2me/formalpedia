-- Prove2me | Theorems.hex_8f.hex_f7.Thm_Formalism_L2_Th1_D_OneLetterGaussEvery_of
-- name    : Formalism.L2.Th1.D.OneLetterGaussEvery_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:42:26.682638+00:00
-- url     : https://prove2.me/theorems/8ff7ba73-1117-5823-bd2d-47b476ca06cd
-- title:
--   D: One Letter Gauss Every of
-- statement:
--   The D construction uses the One Letter Gauss Every of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussEveryOf.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussEveryOf.lean#L19-L23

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

theorem Formalism.L2.Th1.D.OneLetterGaussEvery_of (hNR : Formalism.L2.Th1.CM.CM4 → NRCM) : OneLetterGaussEvery := by sorry
