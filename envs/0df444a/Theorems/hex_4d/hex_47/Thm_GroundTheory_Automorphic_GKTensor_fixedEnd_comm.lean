-- Prove2me | Theorems.hex_4d.hex_47.Thm_GroundTheory_Automorphic_GKTensor_fixedEnd_comm
-- name    : GroundTheory.Automorphic.GKTensor.fixedEnd_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:31:13.33946+00:00
-- url     : https://prove2.me/theorems/4d473dbd-68dd-4994-a8bd-b1f962740886
-- title:
--   GKTensor: fixed End comm
-- statement:
--   The GKTensor construction uses the fixed End comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GKTensor.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/GKTensor.lean#L38-L42

import Mathlib
import Definitions.hex_de.hex_11.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_CoeToRepresentationApply
import Definitions.hex_83.hex_c3.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_KProjApplyEqSelfIff
import Definitions.hex_57.hex_1c.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_TwoFactorUnique
import Definitions.hex_a5.hex_c4.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_Window
import Definitions.hex_4e.hex_00.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GKTensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u
open GroundTheory GroundTheory.Automorphic
attribute [local instance 100] LieRing.ofAssociativeRing
open Set Module RestrictedTensor CompactRep
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.GKTensor
variable {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [T2Space L] [TotallyDisconnectedSpace L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {τ : Representation ℂ L V} (hτ : IsSmooth τ)
  {H : Subgroup L} (hHc : IsCompact (H : Set L)) (hHo : IsOpen (H : Set L))

theorem GroundTheory.Automorphic.GKTensor.fixedEnd_comm {T : End ℂ V} (hT : ∀ g, T * τ g = τ g * T) (v : V) :
    fixedEnd hτ hHc hHo (T v) = T (fixedEnd hτ hHc hHo v) := by sorry
