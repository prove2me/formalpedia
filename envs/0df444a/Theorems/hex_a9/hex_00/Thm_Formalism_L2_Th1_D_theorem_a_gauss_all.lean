-- Prove2me | Theorems.hex_a9.hex_00.Thm_Formalism_L2_Th1_D_theorem_a_gauss_all
-- name    : Formalism.L2.Th1.D.theorem_a_gauss_all
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:50:38.956416+00:00
-- url     : https://prove2.me/theorems/a90067e8-8d0a-57e8-8fe5-c5ece73b210c
-- title:
--   D: theorem a gauss all
-- statement:
--   The D construction uses the theorem a gauss all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussFinalOf.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/OneLetterGaussFinalOf.lean#L19-L22

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_cf.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_OneLetterGaussFinal
import Definitions.hex_df.hex_f1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussFinalOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)

theorem Formalism.L2.Th1.D.theorem_a_gauss_all : ThmAGaussAll := by sorry
