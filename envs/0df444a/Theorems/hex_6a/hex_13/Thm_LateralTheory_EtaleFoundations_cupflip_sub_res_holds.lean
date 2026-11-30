-- Prove2me | Theorems.hex_6a.hex_13.Thm_LateralTheory_EtaleFoundations_cupflip_sub_res_holds
-- name    : LateralTheory.EtaleFoundations.cupflip_sub_res_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:33:54.496132+00:00
-- url     : https://prove2.me/theorems/6a1372e5-2b18-4045-9cdf-85b2ff162ab0
-- title:
--   Etale Foundations: cupflip sub res holds
-- statement:
--   The Etale Foundations construction uses the cupflip sub res holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L43-L46

import Definitions.hex_2b.hex_c7.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPf
import Definitions.hex_bb.hex_8e.Def_Development_EtaleCohomology_TateTwists_CupflipAwExistsPfCochain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.cupflip_sub_res_holds : cupflip_sub_res := by sorry
