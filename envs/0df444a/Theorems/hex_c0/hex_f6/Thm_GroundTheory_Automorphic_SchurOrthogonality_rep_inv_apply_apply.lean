-- Prove2me | Theorems.hex_c0.hex_f6.Thm_GroundTheory_Automorphic_SchurOrthogonality_rep_inv_apply_apply
-- name    : GroundTheory.Automorphic.SchurOrthogonality.rep_inv_apply_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:16:20.114159+00:00
-- url     : https://prove2.me/theorems/c0f6acf1-8d16-5bce-9def-6e1c49a0c186
-- title:
--   Schur Orthogonality: rep inv apply apply
-- statement:
--   The Schur Orthogonality construction uses the rep inv apply apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L125-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L125-L126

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
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  (ν : Measure (G ⧸ Z))
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable {Z ν}

theorem GroundTheory.Automorphic.SchurOrthogonality.rep_inv_apply_apply (σ : Representation ℂ G W) (h : G) (x : W) : σ h⁻¹ (σ h x) = x := by sorry
