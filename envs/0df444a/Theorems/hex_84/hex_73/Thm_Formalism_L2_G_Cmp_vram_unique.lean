-- Prove2me | Theorems.hex_84.hex_73.Thm_Formalism_L2_G_Cmp_vram_unique
-- name    : Formalism.L2.G.Cmp.vram_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:17:24.977253+00:00
-- url     : https://prove2.me/theorems/84734935-831f-5075-a2a9-b6f4c18e5ee9
-- title:
--   Cmp: vram unique
-- statement:
--   The Cmp construction uses the vram unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/ChainFirstChainK.lean#L113-L115

import Definitions.hex_b6.hex_ab.Def_Formalism_LocalRingCardinality_DataKerP
import Definitions.hex_0f.hex_b5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsComplRatCompl
import Definitions.hex_15.hex_9c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ChainFirstChainK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D)

theorem Formalism.L2.G.Cmp.vram_unique (Y : LatInst D) (hv : c.VramDef Y) : Y.Vram = vramC c := by sorry
