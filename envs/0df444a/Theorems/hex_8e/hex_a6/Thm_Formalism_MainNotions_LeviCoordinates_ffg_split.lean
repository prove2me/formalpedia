-- Prove2me | Theorems.hex_8e.hex_a6.Thm_Formalism_MainNotions_LeviCoordinates_ffg_split
-- name    : Formalism.MainNotions.LeviCoordinates.ffg_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:30:02.631807+00:00
-- url     : https://prove2.me/theorems/8ea6baf1-4a4c-4bb6-99a6-1d0648508142
-- title:
--   Levi Coordinates: ffg split
-- statement:
--   The Levi Coordinates construction uses the ffg split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L86-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L86-L98

import Definitions.hex_be.hex_f5.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfHasInfChar
import Definitions.hex_fc.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_FfgZeroOfInt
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

theorem Formalism.MainNotions.LeviCoordinates.ffg_split {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) {φ : Formalism.REAL.UJ ε → ℂ} (hφ : IsDSCoef ε φ) :
    ffg_CoefOf ε σ φ ∨ ffg_Other ε σ φ := by sorry
