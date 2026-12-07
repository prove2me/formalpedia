-- Prove2me | Theorems.hex_9a.hex_85.Thm_GlobalTheory_CompanionTheory_GeomSum_tsum_zpow_le_rpow_div
-- name    : GlobalTheory.CompanionTheory.GeomSum.tsum_zpow_le_rpow_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:28.611914+00:00
-- url     : https://prove2.me/theorems/9a85a4a5-22d1-5fda-a566-cbc7dccab976
-- title:
--   Geom Sum: tsum zpow le rpow div
-- statement:
--   The Geom Sum construction uses the tsum zpow le rpow div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeometricSumBelowThreshold.lean#L8-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeometricSumBelowThreshold.lean#L8-L64

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_d8.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeomSum

theorem GlobalTheory.CompanionTheory.GeomSum.tsum_zpow_le_rpow_div :
    ∀ (q s Y : ℝ), 1 < q → 0 < s → 0 < Y →
      (∑' n : ℤ, (if q ^ n ≤ Y then ENNReal.ofReal (q ^ (s * (n : ℝ))) else 0))
        ≤ ENNReal.ofReal (Y ^ s / (1 - q ^ (-s))) := by sorry
