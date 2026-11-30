-- Prove2me | Theorems.hex_bf.hex_4c.Thm_Formalism_MainNotions_LeviCoordinates_cn_measurable_Psi
-- name    : Formalism.MainNotions.LeviCoordinates.cn_measurable_Psi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:19:13.629143+00:00
-- url     : https://prove2.me/theorems/bf4cb0da-7f4e-55e2-99ed-4f6d9ffbefc5
-- title:
--   Levi Coordinates: cn measurable Psi
-- statement:
--   The Levi Coordinates construction uses the cn measurable Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/CnMeasurablePsi.lean#L75-L81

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

theorem Formalism.MainNotions.LeviCoordinates.cn_measurable_Psi {a : ℕ} (j : Fin a → ℕ) (n0 f : ℕ) (de ts : ℝ) : Measurable (cn_Psi j n0 f de ts) := by sorry
