-- Prove2me | Theorems.hex_83.hex_1e.Thm_GlobalTheory_RingChain_dvd_of_map_dvd_of_isIntegral
-- name    : GlobalTheory.RingChain.dvd_of_map_dvd_of_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:23:01.594711+00:00
-- url     : https://prove2.me/theorems/831e57cf-f594-5c63-8ab3-0de15c4642ef
-- title:
--   Ring Chain: dvd of map dvd of is Integral
-- statement:
--   The Ring Chain construction uses the dvd of map dvd of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityLatticeDescendsIntegralExt.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DivisibilityLatticeDescendsIntegralExt.lean#L11-L32

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisibilityLatticeDescendsIntegralExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.RingChain

theorem GlobalTheory.RingChain.dvd_of_map_dvd_of_isIntegral {A' B : Type} [CommRing A'] [IsDomain A'] [IsIntegrallyClosed A'] [CommRing B]
    [IsDomain B] (g : A' →+* B) (hg : Function.Injective g) (hi : g.IsIntegral) (a x : A') (ha : a ≠ 0)
    (h : g a ∣ g x) : a ∣ x := by sorry
