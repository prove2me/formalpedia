-- Prove2me | Theorems.hex_a3.hex_05.Thm_GroundTheory_Automorphic_RestrictedTensor_orbitMap_apply
-- name    : GroundTheory.Automorphic.RestrictedTensor.orbitMap_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T23:33:52.22594+00:00
-- url     : https://prove2.me/theorems/a305dd62-b1bf-40f3-8bf0-4b02ab5aa7ff
-- title:
--   Restricted Tensor: orbit Map apply
-- statement:
--   The Restricted Tensor construction uses the orbit Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/MatrixCoeff.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/MatrixCoeff.lean#L65-L67

import Mathlib
import Definitions.hex_e7.hex_54.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_MatrixCoeff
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
open Set
open GroundTheory.Automorphic.RestrictedTensor
variable {G : Type*} [Group G] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

theorem GroundTheory.Automorphic.RestrictedTensor.orbitMap_apply (ρ : Representation ℂ G V) (v : V) (c : G →₀ ℂ) :
    orbitMap ρ v c = c.sum fun g a => a • ρ g v := by sorry
