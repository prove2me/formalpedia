-- Prove2me | Theorems.hex_a1.hex_b8.Thm_Formalism_L2_Th1_D_KernelEvery_of
-- name    : Formalism.L2.Th1.D.KernelEvery_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:43:03.248729+00:00
-- url     : https://prove2.me/theorems/a1b86179-d4a7-5c00-a598-a2cf530f340d
-- title:
--   D: Kernel Every of
-- statement:
--   The D construction uses the Kernel Every of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussEveryOf.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussEveryOf.lean#L25-L29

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

theorem Formalism.L2.Th1.D.KernelEvery_of (hNR : Formalism.L2.Th1.CM.CM4 → NRCM) : KernelEvery := by sorry
