-- Prove2me | Theorems.hex_b0.hex_c9.Thm_LateralTheory_EtaleFoundations_PrimPf_C_prod_all
-- name    : LateralTheory.EtaleFoundations.PrimPf.C_prod_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:26:02.850854+00:00
-- url     : https://prove2.me/theorems/b0c93b6e-596b-5a6e-be99-b52ee38f5d5e
-- title:
--   Prim Pf: C prod all
-- statement:
--   The Prim Pf construction uses the C prod all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/CyclotomicPrimitiveRootProductIdentitiesOfAdjoin.lean#L77-L80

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

theorem LateralTheory.EtaleFoundations.PrimPf.C_prod_all (q : ℕ) [NeZero q] :
    ∏ a ∈ range q, (X - C (μ q ^ a)) = (X ^ q - 1 : ℂ[X]) := by sorry
