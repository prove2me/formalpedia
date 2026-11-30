-- Prove2me | Theorems.hex_cd.hex_f0.Thm_Formalism_MainNotions_LeviCoordinates_regular_rep_algebraic_measurable_continuous
-- name    : Formalism.MainNotions.LeviCoordinates.regular_rep_algebraic_measurable_continuous
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:04:50.232124+00:00
-- url     : https://prove2.me/theorems/cdf07fdc-871e-5fc5-b93e-914a2b325c75
-- title:
--   Levi Coordinates: regular rep algebraic measurable continuous
-- statement:
--   The Levi Coordinates construction uses the regular rep algebraic measurable continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/RegularRepAlgebraicMeasurableContinuous.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/RegularRepAlgebraicMeasurableContinuous.lean#L22-L26

import Definitions.hex_8c.hex_36.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionCountCuspOfTrivialIdempotent
import Definitions.hex_66.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ArchimedeanRestrictionStronglyContinuous
import Definitions.hex_84.hex_4c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RegularRepAlgebraicMeasurableContinuous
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
open MeasureTheory NumberField Set Topology
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.regular_rep_algebraic_measurable_continuous (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hu : UnimodF X) :
    RepAlg X ∧ (∀ x y : X.L2, StronglyMeasurable fun g => ⟪x, X.R g y⟫_ℂ) ∧ RepInf X := by sorry
