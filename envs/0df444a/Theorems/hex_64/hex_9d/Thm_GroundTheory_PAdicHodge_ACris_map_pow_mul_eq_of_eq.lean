-- Prove2me | Theorems.hex_64.hex_9d.Thm_GroundTheory_PAdicHodge_ACris_map_pow_mul_eq_of_eq
-- name    : GroundTheory.PAdicHodge.ACris.map_pow_mul_eq_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:14:28.936164+00:00
-- url     : https://prove2.me/theorems/649df46c-d607-534c-9ce7-8f913cf493c3
-- title:
--   ACris: map pow mul eq of eq
-- statement:
--   The ACris construction uses the map pow mul eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L38-L40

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

theorem GroundTheory.PAdicHodge.ACris.map_pow_mul_eq_of_eq (ι : R →+* E) {t x r : R} {τ e : E} {n : ℕ} (ht : ι t = τ)
    (h : t ^ n * x = r) (hr : ι r = e) : τ ^ n * ι x = e := by sorry
