-- Prove2me | Theorems.hex_4c.hex_3b.Thm_Formalism_L2_Fam_DivCQ_xiRamFin_of
-- name    : Formalism.L2.Fam.DivCQ.xiRamFin_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:05:07.483284+00:00
-- url     : https://prove2.me/theorems/4c3b6449-1c7d-535d-b07d-5eb5c7e718f7
-- title:
--   Div CQ: xi Ram Fin of
-- statement:
--   The Div CQ construction uses the xi Ram Fin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L168-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NumberFieldFamilies/RamifiedPrimesTrivialTuple.lean#L168-L179

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}

theorem Formalism.L2.Fam.DivCQ.xiRamFin_of (Tp : TupTied D C nch) (h : XiRamFinE Tp) : XiRamFin Tp := by sorry
