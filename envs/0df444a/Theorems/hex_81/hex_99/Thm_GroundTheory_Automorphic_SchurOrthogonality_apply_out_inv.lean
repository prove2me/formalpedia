-- Prove2me | Theorems.hex_81.hex_99.Thm_GroundTheory_Automorphic_SchurOrthogonality_apply_out_inv
-- name    : GroundTheory.Automorphic.SchurOrthogonality.apply_out_inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:10:37.150169+00:00
-- url     : https://prove2.me/theorems/81990554-21be-4031-8097-bf0f94c45048
-- title:
--   Schur Orthogonality: apply out inv
-- statement:
--   The Schur Orthogonality construction uses the apply out inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L39-L42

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

theorem GroundTheory.Automorphic.SchurOrthogonality.apply_out_inv (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (q : G ⧸ Z) :
    F (q⁻¹).out = F (q.out⁻¹) := by sorry
