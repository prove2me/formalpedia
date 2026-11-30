-- Prove2me | Theorems.hex_c7.hex_0f.Thm_Formalism_MainNotions_LeviCoordinates_cn_hL_nonneg
-- name    : Formalism.MainNotions.LeviCoordinates.cn_hL_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:01.146646+00:00
-- url     : https://prove2.me/theorems/c70f7fc6-a160-57da-a7a3-018f5fc3cb94
-- title:
--   Levi Coordinates: cn h L nonneg
-- statement:
--   The Levi Coordinates construction uses the cn h L nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L30-L31

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cn_hL_nonneg (f j : ℕ) {ts : ℝ} (h0 : 0 < ts) (s : ℝ) : 0 ≤ cn_hL f j ts s := by sorry
