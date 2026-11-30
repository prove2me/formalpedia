-- Prove2me | Theorems.hex_5b.hex_f6.Thm_GroundTheory_Automorphic_CompactRep_isWinProj_kProj
-- name    : GroundTheory.Automorphic.CompactRep.isWinProj_kProj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T01:08:06.334588+00:00
-- url     : https://prove2.me/theorems/5bf67503-a6a2-4d6a-bb91-39d6050d4a38
-- title:
--   Compact Rep: is Win Proj k Proj
-- statement:
--   The Compact Rep construction uses the is Win Proj k Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/KProjApplyEqSelfIff.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/TensorProductTheorem/KProjApplyEqSelfIff.lean#L60-L63

import Mathlib
import Definitions.hex_8c.hex_af.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_KFinite
import Definitions.hex_76.hex_db.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_GenWindow
import Definitions.hex_83.hex_c3.Def_GroundTheory_AutomorphicForms_TensorProductTheorem_KProjApplyEqSelfIff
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
open GroundTheory.Automorphic.CompactRep
open Module Set RestrictedTensor
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [T2Space K] {X : Type*} [AddCommGroup X] [Module ℂ X] {σ : Representation ℂ K X}
variable (hσ : IsKFinite σ) {c : Submodule (MonoidAlgebra ℂ K) σ.asModule}
  (hc : c ∈ isotypicComponents (MonoidAlgebra ℂ K) σ.asModule)

theorem GroundTheory.Automorphic.CompactRep.isWinProj_kProj {M : Type*} [Monoid M] {ρ : Representation ℂ M X}
    (hsub : ∀ Y : Subrepresentation ρ, ∀ k, ∀ y ∈ Y.toSubmodule, σ k y ∈ Y.toSubmodule) :
    IsWinProj ρ (kProj hσ hc) := by sorry
