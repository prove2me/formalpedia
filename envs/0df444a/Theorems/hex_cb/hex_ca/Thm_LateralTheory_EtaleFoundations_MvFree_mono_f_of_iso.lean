-- Prove2me | Theorems.hex_cb.hex_ca.Thm_LateralTheory_EtaleFoundations_MvFree_mono_f_of_iso
-- name    : LateralTheory.EtaleFoundations.MvFree.mono_f_of_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:01.372947+00:00
-- url     : https://prove2.me/theorems/cbcacab4-28fc-5a8f-a349-4dfe341bebbf
-- title:
--   Mv Free: mono f of iso
-- statement:
--   The Mv Free construction uses the mono f of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreePresheafMayerVietorisShortExactHolds.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreePresheafMayerVietorisShortExactHolds.lean#L67-L72

import Definitions.hex_5a.hex_6a.Def_Development_EtaleCohomology_TateTwists_EtaleChainsMayerVietorisShortExactOfFree
import Definitions.hex_26.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleFreePresheafMayerVietorisShortExactHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MvFree

theorem LateralTheory.EtaleFoundations.MvFree.mono_f_of_iso {C : Type*} [Category C] [HasZeroMorphisms C] {S T : ShortComplex C}
    (e : S ≅ T) [Mono S.f] : Mono T.f := by sorry
