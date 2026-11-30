-- Prove2me | Theorems.hex_98.hex_64.Thm_Formalism_MainNotions_LeviCoordinates_ffg_zero_of_int
-- name    : Formalism.MainNotions.LeviCoordinates.ffg_zero_of_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:21:29.313686+00:00
-- url     : https://prove2.me/theorems/9864dd46-b21b-5692-8667-2d0e7cd7a1ce
-- title:
--   Levi Coordinates: ffg zero of int
-- statement:
--   The Levi Coordinates construction uses the ffg zero of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L108-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L108-L131

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool}

theorem Formalism.MainNotions.LeviCoordinates.ffg_zero_of_int {h : Formalism.REAL.UJ ε → ℂ} (hc : Continuous h) (h2 : MemLp h 2 (Formalism.REAL.muG ε))
    (h0 : ∫ g, h g * star (h g) ∂(Formalism.REAL.muG ε) = 0) : h = 0 := by sorry
