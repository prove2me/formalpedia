-- Prove2me | Theorems.hex_bc.hex_b3.Thm_LateralTheory_EtaleFoundations_cupflip_aw_cochain_of
-- name    : LateralTheory.EtaleFoundations.cupflip_aw_cochain_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:01.876608+00:00
-- url     : https://prove2.me/theorems/bcb3c393-a868-40bf-b680-52cc1ddf65cc
-- title:
--   Etale Foundations: cupflip aw cochain of
-- statement:
--   The Etale Foundations construction uses the cupflip aw cochain of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L21-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CupflipAwExistsPfCochain.lean#L21-L41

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

theorem LateralTheory.EtaleFoundations.cupflip_aw_cochain_of (hm : cupflip_ev_mk) (he : cupflip_ev_res) (hs : cupflip_sub_res) :
    cupflip_aw_cochain := by sorry
