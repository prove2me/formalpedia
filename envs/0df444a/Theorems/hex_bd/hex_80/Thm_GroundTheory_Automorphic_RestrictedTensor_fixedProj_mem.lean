-- Prove2me | Theorems.hex_bd.hex_80.Thm_GroundTheory_Automorphic_RestrictedTensor_fixedProj_mem
-- name    : GroundTheory.Automorphic.RestrictedTensor.fixedProj_mem
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T05:25:51.972846+00:00
-- url     : https://prove2.me/theorems/bd80608f-2f59-4329-a8ed-2a6bfa15186f
-- title:
--   Restricted Tensor: fixed Proj mem
-- statement:
--   The Restricted Tensor construction uses the fixed Proj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/Window.lean#L54-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/Window.lean#L54-L63

import Mathlib
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_f4.hex_c5.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Operators
import Definitions.hex_e7.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_MatrixCoeff
import Definitions.hex_a5.hex_c4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Window
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.RestrictedTensor
open Module Set
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
  {K : Subgroup G}

theorem GroundTheory.Automorphic.RestrictedTensor.fixedProj_mem (hρ : IsSmooth ρ) (hKc : IsCompact (K : Set G))
    (hKo : IsOpen (K : Set G)) (X : Subrepresentation ρ) {x : V} (hx : x ∈ X.toSubmodule) :
    (fixedProj ρ hρ hKc hKo x : V) ∈ X.toSubmodule := by sorry
