-- Prove2me | Theorems.hex_8e.hex_bb.Thm_GlobalTheory_CompanionTheory_BZRes_resInd_apply
-- name    : GlobalTheory.CompanionTheory.BZRes.resInd_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:07:12.230755+00:00
-- url     : https://prove2.me/theorems/8ebb2039-e5fa-583d-9b99-dd8eacc182e0
-- title:
--   BZRes: res Ind apply
-- statement:
--   The BZRes construction uses the res Ind apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EGPgTrueEqLastIff.lean#L55-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EGPgTrueEqLastIff.lean#L55-L59

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_bb.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBijectiveOfIsSubquotient
import Definitions.hex_25.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyInv
import Definitions.hex_34.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviProjTwo
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
  {W₁ W₂ : Type} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

theorem GlobalTheory.CompanionTheory.BZRes.resInd_apply {Q P : Subgroup G} {x : G} (σ : Representation ℂ Q W₁) (H : Subgroup P)
    (hH : ∀ p : P, p ∈ H ↔ x * (p : G) * x⁻¹ ∈ Q) (τ : Representation ℂ H W₂) (E : W₁ ≃ₗ[ℂ] W₂)
    (hE : ∀ (h : H) (hq : x * ((h : P) : G) * x⁻¹ ∈ Q) (v : W₁), τ h (E v) = E (σ ⟨_, hq⟩ v))
    (f : smoothPart (ind Q σ)) (p : P) :
    (resInd σ H hH τ E hE f).1.1 p = E (f.1.1 (x * (p : G))) := by sorry

attribute [defeq] GlobalTheory.CompanionTheory.BZRes.resInd_apply
