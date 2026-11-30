-- Prove2me | Theorems.hex_5f.hex_87.Thm_DiscreteGroups_sglob_DzType_dig
-- name    : DiscreteGroups.sglob.DzType.dig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:00:27.886928+00:00
-- url     : https://prove2.me/theorems/5f8743bb-888a-59dd-bcb9-a23e29b2c876
-- title:
--   Dz Type: dig
-- statement:
--   The Dz Type construction uses the dig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigMain.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzDigMain.lean#L8-L37

import Definitions.hex_46.hex_b9.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigDef
import Definitions.hex_ae.hex_a8.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigShift
import Definitions.hex_46.hex_92.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigCover
import Definitions.hex_6c.hex_99.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigTot
import Definitions.hex_e3.hex_9d.Def_Development_DiscreteGroups_GlobalIrreducibility_DzDigMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType

theorem DiscreteGroups.sglob.DzType.dig : Dig := by sorry
