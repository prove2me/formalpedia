-- Prove2me | Theorems.hex_9e.hex_c7.Thm_LateralTheory_DivDb_FinEmbedPf_FinEmbed_of
-- name    : LateralTheory.DivDb.FinEmbedPf.FinEmbed_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:08.704131+00:00
-- url     : https://prove2.me/theorems/9ec7d47f-f8dc-5fd7-8dc4-2a7ecd68b976
-- title:
--   Fin Embed Pf: Fin Embed of
-- statement:
--   The Fin Embed Pf construction uses the Fin Embed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinEmbedPf.lean#L155-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinEmbedPf.lean#L155-L194

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_96.hex_b5.Def_Development_EtaleCohomology_DivisorCycles_FinEmbedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinEmbedPf

theorem LateralTheory.DivDb.FinEmbedPf.FinEmbed_of : FinEmbed := by sorry
