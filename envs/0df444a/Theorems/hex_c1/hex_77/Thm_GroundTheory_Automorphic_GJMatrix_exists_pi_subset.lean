-- Prove2me | Theorems.hex_c1.hex_77.Thm_GroundTheory_Automorphic_GJMatrix_exists_pi_subset
-- name    : GroundTheory.Automorphic.GJMatrix.exists_pi_subset
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:58.372825+00:00
-- url     : https://prove2.me/theorems/c1776bb9-7a62-55f0-9670-eb3133b58da1
-- title:
--   GJMatrix: exists pi subset
-- statement:
--   The GJMatrix construction uses the exists pi subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L98-L106

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable {X : Type*} [AddCommGroup X]
variable [TopologicalSpace X] [IsTopologicalAddGroup X] {𝓗 : Set (AddSubgroup X)}
omit [IsTopologicalAddGroup X]

theorem GroundTheory.Automorphic.GJMatrix.exists_pi_subset {ι : Type*} [Finite ι]
    (hbasis : ∀ W ∈ 𝓝 (0 : X), ∃ H ∈ 𝓗, (H : Set X) ⊆ W) {W : Set (ι → X)} (hW : W ∈ 𝓝 0) :
    ∃ H ∈ 𝓗, (AddSubgroup.pi Set.univ (fun _ : ι ↦ H) : Set (ι → X)) ⊆ W := by sorry
