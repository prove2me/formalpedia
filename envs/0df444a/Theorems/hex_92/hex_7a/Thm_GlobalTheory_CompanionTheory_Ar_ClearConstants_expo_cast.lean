-- Prove2me | Theorems.hex_92.hex_7a.Thm_GlobalTheory_CompanionTheory_Ar_ClearConstants_expo_cast
-- name    : GlobalTheory.CompanionTheory.Ar.ClearConstants.expo_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:10:53.258759+00:00
-- url     : https://prove2.me/theorems/927a5c52-4740-5b99-af48-20ca87df885b
-- title:
--   Clear Constants: expo cast
-- statement:
--   The Clear Constants construction uses the expo cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean#L56-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogDenominatorBoundPrimes.lean#L56-L71

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogDenominatorBoundPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClearConstants

theorem GlobalTheory.CompanionTheory.Ar.ClearConstants.expo_cast {q p : ℕ} (hp : p.Prime) (hd : p - 1 ∣ q) :
    (expo q p : ℝ) = q * (if p = 2 then 2 else 1 / ((p : ℝ) - 1)) := by sorry
