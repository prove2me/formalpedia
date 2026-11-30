-- Prove2me | Theorems.hex_aa.hex_05.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_ge_f295ee52c56f
-- name    : P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_ge_f295ee52c56f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:42:47.011478+00:00
-- url     : https://prove2.me/theorems/aa05f149-0576-52b3-875b-10b1e0f138a5
-- title:
--   P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of ge f295ee52c56f: P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of ge f295ee52c56f
-- statement:
--   The P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of ge f295ee52c56f construction uses the P2 M Ground Theory Heights  Heights Flag Bundles zonal Kernel of ge f295ee52c56f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FlagBundles/ZonalPairingCalculus.lean#L75-L86

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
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
open Polynomial MeasureTheory Set
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_ge_f295ee52c56f {x y : ℝ} (hx : x < 1) (hy : -1 < y) (hxy : x ≤ y) :
    zonalKernel x y = (1 / 2) * Real.log (1 + y) + (1 / 2) * Real.log (1 - x) - Real.log 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FlagBundles».«zonalKernel_of_ge» := P2M_GroundTheory_Heights__Heights_FlagBundles_zonalKernel_of_ge_f295ee52c56f
