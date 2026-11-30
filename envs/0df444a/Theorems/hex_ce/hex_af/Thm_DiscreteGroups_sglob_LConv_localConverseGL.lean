-- Prove2me | Theorems.hex_ce.hex_af.Thm_DiscreteGroups_sglob_LConv_localConverseGL
-- name    : DiscreteGroups.sglob.LConv.localConverseGL
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:11:16.370312+00:00
-- url     : https://prove2.me/theorems/ceaf6d81-a530-5194-9622-cbc7275ae703
-- title:
--   LConv: local Converse GL
-- statement:
--   The LConv construction uses the local Converse GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvFinal.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvFinal.lean#L18-L20

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ef.hex_09.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGlue
import Definitions.hex_cc.hex_fb.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnitOf
import Definitions.hex_34.hex_5c.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvDens
import Definitions.hex_44.hex_0b.Def_Development_DiscreteGroups_GlobalIrreducibility_LConv
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Definitions.hex_ce.hex_43.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvUnif
import Definitions.hex_d5.hex_e0.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKM
import Definitions.hex_0c.hex_05.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrr
import Definitions.hex_c0.hex_7d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSep
import Definitions.hex_97.hex_e6.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvGen
import Definitions.hex_8c.hex_0a.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvKir
import Definitions.hex_c8.hex_46.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvBig
import Definitions.hex_4e.hex_c4.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv

theorem DiscreteGroups.sglob.LConv.localConverseGL : GlobalTheory.Published.LocalConverseGL := by sorry
