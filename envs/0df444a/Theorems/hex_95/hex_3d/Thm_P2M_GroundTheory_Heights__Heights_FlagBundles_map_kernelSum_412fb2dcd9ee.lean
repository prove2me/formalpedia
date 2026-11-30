-- Prove2me | Theorems.hex_95.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_map_kernelSum_412fb2dcd9ee
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_map_kernelSum_412fb2dcd9ee
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:18.779919+00:00
-- url     : https://prove2.me/theorems/953dfcb1-0dd3-4904-b392-17519bc9cc72
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles map kernel Sum 412fb2dcd9ee: P2 M Ground Theory Heights  Heights Flag Bundles map kernel Sum 412fb2dcd9ee
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles map kernel Sum 412fb2dcd9ee construction uses the P2 M Ground Theory Heights  Heights Flag Bundles map kernel Sum 412fb2dcd9ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L40-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L40-L42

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_map_kernelSum_412fb2dcd9ee {T : Type*} [CommRing T] (φ : S →+* T) (a b : S) (k : ℕ) :
    φ (kernelSum a b k) = kernelSum (φ a) (φ b) k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«map_kernelSum» := P2M_GroundTheory_Heights__Heights_FlagBundles_map_kernelSum_412fb2dcd9ee
