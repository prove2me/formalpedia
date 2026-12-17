-- Prove2me | Theorems.hex_82.hex_14.Thm_GlobalTheory_CompanionTheory_CompConjPlace_exists_embed
-- name    : GlobalTheory.CompanionTheory.CompConjPlace.exists_embed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:52:55.268044+00:00
-- url     : https://prove2.me/theorems/8214c2d6-aa3f-5d8f-9895-7efe8f46af56
-- title:
--   Comp Conj Place: exists embed
-- statement:
--   The Comp Conj Place construction uses the exists embed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveInvTranspose.lean#L70-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SurjectiveInvTranspose.lean#L70-L97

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
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_6b.hex_b7.Thm_Formalism_UG_Final_SplitPts
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj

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

theorem GlobalTheory.CompanionTheory.CompConjPlace.exists_embed (ρ : Representation ℂ G X) (τ : Representation ℂ G V) (hτ : τ.IsIrreducible) {ι : Type*}
    (T : ι → X →ₗ[ℂ] V) (hT : ∀ i g x, T i (ρ g x) = τ g (T i x)) (hinj : ∀ x, (∀ i, T i x = 0) → x = 0)
    (y : X) (hy : y ≠ 0) (hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i => T i y))) :
    ∃ Φ : V →ₗ[ℂ] X, Φ ≠ 0 ∧ ∀ g v, Φ (τ g v) = ρ g (Φ v) := by sorry
