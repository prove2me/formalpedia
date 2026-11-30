-- Prove2me | Theorems.hex_92.hex_1d.Thm_GroundTheory_Automorphic_SchurOrthogonality_exists_dual_apply_eq_one
-- name    : GroundTheory.Automorphic.SchurOrthogonality.exists_dual_apply_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:19.950637+00:00
-- url     : https://prove2.me/theorems/921dafa5-03cc-490a-8a02-24dee53706a6
-- title:
--   Schur Orthogonality: exists dual apply eq one
-- statement:
--   The Schur Orthogonality construction uses the exists dual apply eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L372-L389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L372-L389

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
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {σ : Representation ℂ G W}

theorem GroundTheory.Automorphic.SchurOrthogonality.exists_dual_apply_eq_one (hπs : IsSmooth π) [π.IsIrreducible] :
    ∃ (v : V) (ψ : smoothVectors (Representation.dual π)), (ψ : Module.Dual ℂ V) v = 1 := by sorry
