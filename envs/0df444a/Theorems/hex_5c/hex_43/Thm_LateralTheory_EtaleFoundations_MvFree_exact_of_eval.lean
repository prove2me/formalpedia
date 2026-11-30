-- Prove2me | Theorems.hex_5c.hex_43.Thm_LateralTheory_EtaleFoundations_MvFree_exact_of_eval
-- name    : LateralTheory.EtaleFoundations.MvFree.exact_of_eval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:30:04.604793+00:00
-- url     : https://prove2.me/theorems/5c433418-d311-5846-bbb0-c47758c466de
-- title:
--   Mv Free: exact of eval
-- statement:
--   The Mv Free construction uses the exact of eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreePresheafMayerVietorisShortExactHolds.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreePresheafMayerVietorisShortExactHolds.lean#L44-L49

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

theorem LateralTheory.EtaleFoundations.MvFree.exact_of_eval {C D : Type*} [Category C] [Category D] [Abelian D]
    (S : ShortComplex (C ⥤ D)) (h : ∀ X, (S.map ((evaluation C D).obj X)).Exact) : S.Exact := by sorry
