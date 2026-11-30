-- Prove2me | Theorems.hex_68.hex_63.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_one_neg_one_1878f4691fbc
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_one_neg_one_1878f4691fbc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:42:40.218802+00:00
-- url     : https://prove2.me/theorems/68631fa5-a051-4cdf-9cf1-b0ff8be79748
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum one neg one 1878f4691fbc: P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum one neg one 1878f4691fbc
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum one neg one 1878f4691fbc construction uses the P2 M Ground Theory Heights  Heights Flag Bundles kernel Sum one neg one 1878f4691fbc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/PGKernelIdentity.lean#L58-L64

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

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_one_neg_one_1878f4691fbc (k : ℕ) : kernelSum (1 : S) (-1) k = -(2 * k : S) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«kernelSum_one_neg_one» := P2M_GroundTheory_Heights__Heights_FlagBundles_kernelSum_one_neg_one_1878f4691fbc
