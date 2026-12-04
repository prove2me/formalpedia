-- Prove2me | Theorems.hex_c3.hex_1b.Thm_Formalism_IndefR_ThmB_InputsHecke_isCMExt
-- name    : Formalism.IndefR.ThmB.InputsHecke.isCMExt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:55:53.336636+00:00
-- url     : https://prove2.me/theorems/c31bcd8c-851d-52d6-9fb8-d8158625e445
-- title:
--   Inputs Hecke: is CMExt
-- statement:
--   The Inputs Hecke construction uses the is CMExt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/HeckeNonvanishing/InputsHecke.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/HeckeNonvanishing/InputsHecke.lean#L13-L14

import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_c0.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NotRootUnity
import Definitions.hex_e3.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_Imports
import Definitions.hex_06.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_InputsHecke
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.ThmB Formalism.IndefR.ThmB.InputsHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.ThmB.InputsHecke.isCMExt (D : D7) : HeckeCharacterZeroLocus.ThmBIn.IsCMExt D.host.F D.host.E D.sp.cm.sig := by sorry
