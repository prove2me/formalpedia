-- Prove2me | Theorems.hex_c6.hex_b4.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_add_mul_kernelSum_cf9e68a30f29
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_add_mul_kernelSum_cf9e68a30f29
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:42:08.854334+00:00
-- url     : https://prove2.me/theorems/c6b441c9-9ba6-4aee-bb0b-13845ad767ef
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles add mul kernel Sum cf9e68a30f29: P2 M Ground Theory Heights  Heights Flag Bundles add mul kernel Sum cf9e68a30f29
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles add mul kernel Sum cf9e68a30f29 construction uses the P2 M Ground Theory Heights  Heights Flag Bundles add mul kernel Sum cf9e68a30f29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L32-L38

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_cf.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PGKernelIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial Finset
variable {S : Type*} [CommRing S]

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_add_mul_kernelSum_cf9e68a30f29 (a b : S) (k : ℕ) :
    (a + b) * kernelSum a b k = b * (a ^ (2 * k) - b ^ (2 * k)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«add_mul_kernelSum» := P2M_GroundTheory_Heights__Heights_FlagBundles_add_mul_kernelSum_cf9e68a30f29
