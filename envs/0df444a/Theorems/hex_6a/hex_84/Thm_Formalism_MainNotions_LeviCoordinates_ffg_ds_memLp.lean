-- Prove2me | Theorems.hex_6a.hex_84.Thm_Formalism_MainNotions_LeviCoordinates_ffg_ds_memLp
-- name    : Formalism.MainNotions.LeviCoordinates.ffg_ds_memLp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:20:15.304998+00:00
-- url     : https://prove2.me/theorems/6a84be7a-d7e0-56e7-b922-d4d1a1b9bc62
-- title:
--   Levi Coordinates: ffg ds mem Lp
-- statement:
--   The Levi Coordinates construction uses the ffg ds mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/FfgZeroOfInt.lean#L100-L102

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

theorem Formalism.MainNotions.LeviCoordinates.ffg_ds_memLp {φ : Formalism.REAL.UJ ε → ℂ} (hφ : IsDSCoef ε φ) : MemLp φ 2 (Formalism.REAL.muG ε) := by sorry
