-- Prove2me | Theorems.hex_a3.hex_2e.Thm_GroundTheory_Automorphic_SchurOrthogonality_continuous_apply_out
-- name    : GroundTheory.Automorphic.SchurOrthogonality.continuous_apply_out
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:28.06487+00:00
-- url     : https://prove2.me/theorems/a32e65b4-10ac-4273-8c90-b03ec45ca739
-- title:
--   Schur Orthogonality: continuous apply out
-- statement:
--   The Schur Orthogonality construction uses the continuous apply out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L46-L51

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate
variable {G : Type*} [Group G] {Z : Subgroup G} {β : Type*} {F : G → β}
variable [Z.Normal]
variable [TopologicalSpace G] [TopologicalSpace β]

theorem GroundTheory.Automorphic.SchurOrthogonality.continuous_apply_out (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (hc : Continuous F) :
    Continuous fun q : G ⧸ Z => F q.out := by sorry
