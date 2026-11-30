-- Prove2me | Theorems.hex_84.hex_99.Thm_Formalism_MainNotions_LeviCoordinates_cn_measurable_cnt
-- name    : Formalism.MainNotions.LeviCoordinates.cn_measurable_cnt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:11.596069+00:00
-- url     : https://prove2.me/theorems/84998891-f1e2-5fbd-99eb-2c0005e07dcf
-- title:
--   Levi Coordinates: cn measurable cnt
-- statement:
--   The Levi Coordinates construction uses the cn measurable cnt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurableSetReg.lean#L31-L33

import Definitions.hex_de.hex_1c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnDensNonneg
import Definitions.hex_ed.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnKappaBoundAbs
import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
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

theorem Formalism.MainNotions.LeviCoordinates.cn_measurable_cnt {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (de : ℝ) : Measurable (cn_cnt j n0 f de) := by sorry
