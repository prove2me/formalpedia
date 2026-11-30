-- Prove2me | Theorems.hex_6b.hex_b9.Thm_Formalism_MainNotions_LeviCoordinates_cn_hT_of_mem
-- name    : Formalism.MainNotions.LeviCoordinates.cn_hT_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:20:03.577148+00:00
-- url     : https://prove2.me/theorems/6bb9c932-b0fc-54f5-a7b8-7355b0f92eb0
-- title:
--   Levi Coordinates: cn h T of mem
-- statement:
--   The Levi Coordinates construction uses the cn h T of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L24-L26

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem Formalism.MainNotions.LeviCoordinates.cn_hT_of_mem (f n0 j : ℕ) {s : ℝ} (h0 : 0 < s) (h1 : s < 1 / 2) :
    cn_hT f n0 j s = s ^ (2 * j * n0 * f) * (2 * (f : ℝ) * j / s) := by sorry
