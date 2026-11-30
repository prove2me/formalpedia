-- Prove2me | Theorems.hex_b4.hex_73.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_adj
-- name    : Formalism.MainNotions.LeviCoordinates.pj_tr_adj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:48:02.035551+00:00
-- url     : https://prove2.me/theorems/b4737c59-b583-4198-9575-7e11217f09af
-- title:
--   Levi Coordinates: pj tr adj
-- statement:
--   The Levi Coordinates construction uses the pj tr adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjTrInnerPure.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/PjTrInnerPure.lean#L54-L59

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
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
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX

theorem Formalism.MainNotions.LeviCoordinates.pj_tr_adj (g : X.I.Ginf) : ContinuousLinearMap.adjoint (X.σs g) ∘L X.σs g = 1 := by sorry
