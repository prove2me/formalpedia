-- Prove2me | Theorems.hex_cc.hex_f2.Thm_Formalism_MainNotions_LeviCoordinates_cu_core_of_last
-- name    : Formalism.MainNotions.LeviCoordinates.cu_core_of_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:23:36.42192+00:00
-- url     : https://prove2.me/theorems/ccf2f94a-1a24-5217-befa-f219449193d3
-- title:
--   Levi Coordinates: cu core of last
-- statement:
--   The Levi Coordinates construction uses the cu core of last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionStatementOfFinal.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/ProjectionStatementOfFinal.lean#L39-L41

import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Definitions.hex_fc.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfFinal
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
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.cu_core_of_last (X : CData) {n₀ : ℕ} {A : ℝ} (hn₀ : 1 ≤ n₀) (hX : X.HypB n₀ A) (h : cu.Last X) : cu.Core X := by sorry
