-- Prove2me | Theorems.hex_9e.hex_89.Thm_GroundTheory_PAdicHodge_ACris_map_eq_map_pow_mul_of_fixed
-- name    : GroundTheory.PAdicHodge.ACris.map_eq_map_pow_mul_of_fixed
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:14:15.121789+00:00
-- url     : https://prove2.me/theorems/9e89a240-dc60-54f0-aff5-f197ccb49f48
-- title:
--   ACris: map eq map pow mul of fixed
-- statement:
--   The ACris construction uses the map eq map pow mul of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L15-L20

import Mathlib
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {S R E D : Type*} [CommRing S] [CommRing R] [CommRing E] [CommRing D]

theorem GroundTheory.PAdicHodge.ACris.map_eq_map_pow_mul_of_fixed (g : S →+* R) (f : R →+* R) (ψ : S → S) {y c₀ : S} {t c x : R}
    {n : ℕ} (hc : g c₀ = c) (hy : g y = t ^ n * x) (hx : f x = x)
    (h : g (ψ^[1] y) = (c ^ 1 * t) ^ n * f^[1] x) : g (ψ y) = g (c₀ ^ n * y) := by sorry
