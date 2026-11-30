-- Prove2me | Theorems.hex_ad.hex_bd.Thm_Formalism_MainNotions_LeviCoordinates_cn_cnt_nonneg
-- name    : Formalism.MainNotions.LeviCoordinates.cn_cnt_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:18:15.423277+00:00
-- url     : https://prove2.me/theorems/adbd7dab-55f4-583d-a2c4-f1403da70bd5
-- title:
--   Levi Coordinates: cn cnt nonneg
-- statement:
--   The Levi Coordinates construction uses the cn cnt nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L14-L16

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

theorem Formalism.MainNotions.LeviCoordinates.cn_cnt_nonneg {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) {de : ℝ} (hde : 0 ≤ de) {t : Fin a → ℝ} (ht : t ∈ cn_Reg a) :
    0 ≤ cn_cnt j n0 f de t := by sorry
