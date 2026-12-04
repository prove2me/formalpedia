-- Prove2me | Theorems.hex_b4.hex_61.Thm_Formalism_IndefR_Fock_Final_fockNormO_of_drho
-- name    : Formalism.IndefR.Fock.Final.fockNormO_of_drho
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:29:04.282014+00:00
-- url     : https://prove2.me/theorems/b461c627-5a46-5070-92ce-4c170cc480be
-- title:
--   Final: fock Norm O of drho
-- statement:
--   The Final construction uses the fock Norm O of drho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/NormDeltaLowOfFockDeltaLow.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FockTheta/NormDeltaLowOfFockDeltaLow.lean#L18-L20

import Definitions.hex_18.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjInvOfReal
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Definitions.hex_e1.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_IntegralTranslate
import Definitions.hex_57.hex_06.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_SquareNormIntegralNonneg
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_2d.hex_4c.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_DeltaPf
import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.IndefR.Fock.Sk
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Final

theorem Formalism.IndefR.Fock.Final.fockNormO_of_drho {D : D7} (hT : ThetaDRho D) (hL : DRhoLin D) (hC : DRhoComm D) : FockNormO D := by sorry
