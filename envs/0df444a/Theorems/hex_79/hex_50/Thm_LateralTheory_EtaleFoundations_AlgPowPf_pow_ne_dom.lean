-- Prove2me | Theorems.hex_79.hex_50.Thm_LateralTheory_EtaleFoundations_AlgPowPf_pow_ne_dom
-- name    : LateralTheory.EtaleFoundations.AlgPowPf.pow_ne_dom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T10:43:42.27518+00:00
-- url     : https://prove2.me/theorems/79504468-0960-5d66-9a7c-e37f0dabfe18
-- title:
--   Alg Pow Pf: pow ne dom
-- statement:
--   The Alg Pow Pf construction uses the pow ne dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/AlgPowPfR.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/AlgPowPfR.lean#L23-L28

import Definitions.hex_7d.hex_30.Def_Development_EtaleCohomology_TateTwists_TwSecLocPfZarR
import Definitions.hex_b3.hex_c0.Def_Development_EtaleCohomology_TateTwists_AlgPowPfR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AlgPowPf

theorem LateralTheory.EtaleFoundations.AlgPowPf.pow_ne_dom {K : Type} [CommRing K] (q : ℕ) [NeZero q] (z : K)
    (hz : IsPrimitiveRoot z q) (a b : (ZMod q)ˣ) (h : a ≠ b) :
    z ^ (a : ZMod q).val ≠ z ^ (b : ZMod q).val := by sorry
