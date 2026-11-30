-- Prove2me | Theorems.hex_4d.hex_e6.Thm_GroundTheory_Automorphic_SchurOrthogonality_integral_pos_of_apply_pos
-- name    : GroundTheory.Automorphic.SchurOrthogonality.integral_pos_of_apply_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:16:49.224802+00:00
-- url     : https://prove2.me/theorems/4de63477-5f2b-40dd-aec9-3967fe256e96
-- title:
--   Schur Orthogonality: integral pos of apply pos
-- statement:
--   The Schur Orthogonality construction uses the integral pos of apply pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L533-L540
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L533-L540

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
  {Z : Subgroup G} [Z.Normal] [MeasurableSpace (G ⧸ Z)] [BorelSpace (G ⧸ Z)]
  {ν : Measure (G ⧸ Z)}
  {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}

theorem GroundTheory.Automorphic.SchurOrthogonality.integral_pos_of_apply_pos [ν.IsOpenPosMeasure] {F : G → ℝ}
    (hF : ∀ g, ∀ z ∈ Z, F (g * z) = F g) (hFc : Continuous F) (hnn : ∀ g, 0 ≤ F g)
    (hint : Integrable (fun q : G ⧸ Z => F q.out) ν) {g₀ : G} (hpos : 0 < F g₀) :
    0 < ∫ q : G ⧸ Z, F q.out ∂ν := by sorry
