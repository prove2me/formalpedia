-- Prove2me | Theorems.hex_4c.hex_7c.Thm_GlobalTheory_CompanionTheory_CompConjPlace_exists_embed_fin
-- name    : GlobalTheory.CompanionTheory.CompConjPlace.exists_embed_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:05:29.67515+00:00
-- url     : https://prove2.me/theorems/4c7cf07b-1df1-51a3-885a-41a0073393c4
-- title:
--   Comp Conj Place: exists embed fin
-- statement:
--   The Comp Conj Place construction uses the exists embed fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveInvTranspose.lean#L26-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveInvTranspose.lean#L26-L68

import Mathlib
import Definitions.hex_90.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_UniqueSaturation_DescentOffPrescribedPlaces
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_cf.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_PeakCone
import Definitions.hex_c3.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadSplit
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_e1.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EquivContraLocComp
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalComponentsThetaPull
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EquivContra
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_fb.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveInvTranspose
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open GlobalTheory.SplitPts
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompConjPlace
variable {G X V : Type} [Group G] [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.CompConjPlace.exists_embed_fin (ρ : Representation ℂ G X) (τ : Representation ℂ G V) (hτ : τ.IsIrreducible) :
    ∀ (r : ℕ) (N : Submodule ℂ X) (T : Fin r → X →ₗ[ℂ] V), (∀ g, ∀ z ∈ N, ρ g z ∈ N) → N ≠ ⊥ →
      (∀ j g x, T j (ρ g x) = τ g (T j x)) → (∀ z ∈ N, (∀ j, T j z = 0) → z = 0) →
      ∃ Φ : V →ₗ[ℂ] X, Φ ≠ 0 ∧ ∀ g v, Φ (τ g v) = ρ g (Φ v) := by sorry
