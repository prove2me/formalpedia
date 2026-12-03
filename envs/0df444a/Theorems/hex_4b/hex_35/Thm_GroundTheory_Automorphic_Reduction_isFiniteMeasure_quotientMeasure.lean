-- Prove2me | Theorems.hex_4b.hex_35.Thm_GroundTheory_Automorphic_Reduction_isFiniteMeasure_quotientMeasure
-- name    : GroundTheory.Automorphic.Reduction.isFiniteMeasure_quotientMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:06:24.36714+00:00
-- url     : https://prove2.me/theorems/4b3540b1-6cb1-5975-a933-f03fc4d371a2
-- title:
--   Reduction: is Finite Measure quotient Measure
-- statement:
--   The Reduction construction uses the is Finite Measure quotient Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L187-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/Reduction.lean#L187-L257

import Mathlib
import Definitions.hex_25.hex_52.Def_GroundTheory_AutomorphicForms_NormDetDiagUnitsPosRealToUnits
import Definitions.hex_39.hex_12.Def_GroundTheory_AutomorphicForms_ReductionSplitting
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
import Definitions.hex_09.hex_a1.Def_GroundTheory_AutomorphicForms_Reduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory.Global GroundTheory.Global.IdeleGroup
open MeasureTheory
open scoped Pointwise ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.isFiniteMeasure_quotientMeasure (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] :
    IsFiniteMeasure (RightCosetSpace.quotientMeasure (rationalGLOne K n) μ) := by sorry
