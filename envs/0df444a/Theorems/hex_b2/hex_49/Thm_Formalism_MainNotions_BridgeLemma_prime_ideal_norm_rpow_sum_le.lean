-- Prove2me | Theorems.hex_b2.hex_49.Thm_Formalism_MainNotions_BridgeLemma_prime_ideal_norm_rpow_sum_le
-- name    : Formalism.MainNotions.BridgeLemma.prime_ideal_norm_rpow_sum_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T05:40:28.831051+00:00
-- url     : https://prove2.me/theorems/b249ce92-b4b2-4aff-a892-b882cebd024a
-- title:
--   Bridge Lemma: prime ideal norm rpow sum le
-- statement:
--   The Bridge Lemma construction uses the prime ideal norm rpow sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PrimeIdealNormRpowSumLe.lean#L64-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/PrimeIdealNormRpowSumLe.lean#L64-L94

import Mathlib
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open NumberField IsDedekindDomain Ideal

theorem Formalism.MainNotions.BridgeLemma.prime_ideal_norm_rpow_sum_le (F : Type) [Field F] [NumberField F] (s : ℝ) (hs : 2 ≤ s) :
    ∑' p : HeightOneSpectrum (𝓞 F), ((absNorm p.asIdeal : ℕ) : ℝ) ^ (-s) ≤ (Module.finrank ℚ F : ℝ) * 2 ^ (2 - s) := by sorry
