-- Prove2me | Theorems.hex_6e.hex_dd.Thm_GroundTheory_PAdicHodge_ACris_sub_eq_map_of_pow_mul
-- name    : GroundTheory.PAdicHodge.ACris.sub_eq_map_of_pow_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:13:55.66249+00:00
-- url     : https://prove2.me/theorems/6edda57c-d25c-54bc-b0a2-e660cd9dbe6c
-- title:
--   ACris: sub eq map of pow mul
-- statement:
--   The ACris construction uses the sub eq map of pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FundamentalSeqBCris.lean#L42-L46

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

theorem GroundTheory.PAdicHodge.ACris.sub_eq_map_of_pow_mul {F : Type*} [Field F] (j : D →+* F) {T w c a : D} {z X : F} {n : ℕ}
    (hT : j T ≠ 0) (hX : j T ^ n * X = j a) (hz : z * j T ^ n = j w) (hc : c * T ^ n = a - w) :
    X - z = j c := by sorry
