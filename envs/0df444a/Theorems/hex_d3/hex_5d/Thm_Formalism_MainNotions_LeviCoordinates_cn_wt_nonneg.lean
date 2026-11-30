-- Prove2me | Theorems.hex_d3.hex_5d.Thm_Formalism_MainNotions_LeviCoordinates_cn_wt_nonneg
-- name    : Formalism.MainNotions.LeviCoordinates.cn_wt_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:52:10.39972+00:00
-- url     : https://prove2.me/theorems/d35db398-91c0-53be-81ea-7ea60e6850b9
-- title:
--   Levi Coordinates: cn wt nonneg
-- statement:
--   The Levi Coordinates construction uses the cn wt nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L11-L12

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

theorem Formalism.MainNotions.LeviCoordinates.cn_wt_nonneg {a : ℕ} (j : Fin a → ℕ) (f : ℕ) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) : 0 ≤ cn_wt j f t := by sorry
