-- Prove2me | Theorems.hex_c3.hex_f4.Thm_GroundTheory_PAdicHodge_ACris_map_eq_self_of_pow_mul_eq
-- name    : GroundTheory.PAdicHodge.ACris.map_eq_self_of_pow_mul_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:13:58.581781+00:00
-- url     : https://prove2.me/theorems/c3f4916f-3f60-5f19-b11f-9dc89330c7f7
-- title:
--   ACris: map eq self of pow mul eq
-- statement:
--   The ACris construction uses the map eq self of pow mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L29-L36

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

theorem GroundTheory.PAdicHodge.ACris.map_eq_self_of_pow_mul_eq (g : S →+* R) (f : R →+* R) (ψ : S → S) {y c₀ : S} {t c x : R}
    {n : ℕ} (hc : g c₀ = c) (hu : IsUnit (g c₀ * t)) (hx : t ^ n * x = g y) (hψ : ψ y = c₀ ^ n * y)
    (h : g (ψ^[1] y) = (c ^ 1 * t) ^ n * f^[1] x) : f x = x := by sorry
