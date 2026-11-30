-- Prove2me | Theorems.hex_d2.hex_24.Thm_LateralTheory_EtaleFoundations_PrimPf_image_range
-- name    : LateralTheory.EtaleFoundations.PrimPf.image_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:25:50.575143+00:00
-- url     : https://prove2.me/theorems/d224473b-8cfd-5d37-88ea-0c5f0c3ee316
-- title:
--   Prim Pf: image range
-- statement:
--   The Prim Pf construction uses the image range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L52-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L52-L60

import Definitions.hex_60.hex_f6.Def_Development_EtaleCohomology_TateTwists_PrimitiveRootsOfUnityBasicIdentities
import Definitions.hex_e4.hex_5e.Def_Development_EtaleCohomology_TateTwists_CyclotomicPrimitiveRootProductIdentitiesOfAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Finset GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimPf

theorem LateralTheory.EtaleFoundations.PrimPf.image_range (q : ℕ) [NeZero q] :
    (range q).image (fun a => μ q ^ a) = nthRootsFinset q (1 : ℂ) := by sorry
