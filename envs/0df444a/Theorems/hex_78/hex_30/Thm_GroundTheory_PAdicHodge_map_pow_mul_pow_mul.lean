-- Prove2me | Theorems.hex_78.hex_30.Thm_GroundTheory_PAdicHodge_map_pow_mul_pow_mul
-- name    : GroundTheory.PAdicHodge.map_pow_mul_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:33:22.826483+00:00
-- url     : https://prove2.me/theorems/7830aab5-5c67-5c99-916c-a08b1e39607c
-- title:
--   PAdic Hodge: map pow mul pow mul
-- statement:
--   The PAdic Hodge construction uses the map pow mul pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L69-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/FontaineLemmaInvariants.lean#L69-L71

import Mathlib
import Definitions.hex_84.hex_8d.Def_GroundTheory_PAdicHodge_FontaineLemma
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular
import Definitions.hex_cd.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaInvariants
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
open _root_.WittVector Polynomial
variable {R S T L : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing L]

theorem GroundTheory.PAdicHodge.map_pow_mul_pow_mul (g : S →+* R) {c : S} {c' : R} (hc : g c = c') (n m : ℕ) (t z : S) :
    g ((c ^ n * t) ^ m * z) = (c' ^ n * g t) ^ m * g z := by sorry
