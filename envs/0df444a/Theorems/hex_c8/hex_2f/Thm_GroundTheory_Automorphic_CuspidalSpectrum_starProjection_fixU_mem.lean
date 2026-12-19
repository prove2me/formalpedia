-- Prove2me | Theorems.hex_c8.hex_2f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_starProjection_fixU_mem
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.starProjection_fixU_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:25:31.471068+00:00
-- url     : https://prove2.me/theorems/c82f8587-d94c-5006-b37b-a0c20000e2c7
-- title:
--   Cuspidal Spectrum: star Projection fix U mem
-- statement:
--   The Cuspidal Spectrum construction uses the star Projection fix U mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmpty.lean#L41-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmpty.lean#L41-L62

import Mathlib
import Definitions.hex_47.hex_48.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmptyOps
import Definitions.hex_19.hex_d5.Def_GroundTheory_AutomorphicForms_MultiplicityOne_ArchTypeExists
import Definitions.hex_4a.hex_b2.Def_GroundTheory_AutomorphicForms_L2LocalComponents_NonEmpty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm Reduction
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.CuspidalSpectrum.starProjection_fixU_mem {V : Submodule ℂ (CuspL2 μ)} (hVc : IsClosed (V : Set (CuspL2 μ)))
    (hV : (cuspRepT μ).IsInvariant V) (U : Subgroup (AdelicGLn.integralFiniteGL K n)) {x : CuspL2 μ}
    (hx : x ∈ V) : (fixU μ U).starProjection x ∈ V := by sorry
