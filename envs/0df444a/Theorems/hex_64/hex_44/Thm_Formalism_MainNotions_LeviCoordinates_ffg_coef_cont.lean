-- Prove2me | Theorems.hex_64.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_ffg_coef_cont
-- name    : Formalism.MainNotions.LeviCoordinates.ffg_coef_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:20:14.395886+00:00
-- url     : https://prove2.me/theorems/6444a0d8-927b-5763-b7d7-b1a274c77e4e
-- title:
--   Levi Coordinates: ffg coef cont
-- statement:
--   The Levi Coordinates construction uses the ffg coef cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L61-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L61-L67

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

theorem Formalism.MainNotions.LeviCoordinates.ffg_coef_cont {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (v w : H) :
    Continuous (coefOn (ε := ε) σ v w) := by sorry
