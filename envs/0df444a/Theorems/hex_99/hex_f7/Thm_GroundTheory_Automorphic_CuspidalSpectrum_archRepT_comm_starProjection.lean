-- Prove2me | Theorems.hex_99.hex_f7.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archRepT_comm_starProjection
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archRepT_comm_starProjection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:25:20.50548+00:00
-- url     : https://prove2.me/theorems/99f741b9-05bb-522c-a247-8a1203b6470e
-- title:
--   Cuspidal Spectrum: arch Rep T comm star Projection
-- statement:
--   The Cuspidal Spectrum construction uses the arch Rep T comm star Projection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmpty.lean#L64-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/NonEmpty.lean#L64-L70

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archRepT_comm_starProjection {V : Submodule ℂ (CuspL2 μ)} [CompleteSpace V]
    (hV : (cuspRepT μ).IsInvariant V) (a : archGroup K n) :
    V.starProjection ∘L archRepT μ a = archRepT μ a ∘L V.starProjection := by sorry
