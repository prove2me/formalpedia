-- Prove2me | Theorems.hex_d4.hex_0f.Thm_GlobalTheory_CompanionTheory_IsoTypes_finiteDimensional_types_of_irred
-- name    : GlobalTheory.CompanionTheory.IsoTypes.finiteDimensional_types_of_irred
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T21:23:09.958242+00:00
-- url     : https://prove2.me/theorems/d40f6a09-b88e-5692-8ef3-bede2918e971
-- title:
--   Iso Types: finite Dimensional types of irred
-- statement:
--   The Iso Types construction uses the finite Dimensional types of irred property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L169-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L169-L195

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutMult
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IsoTypes
variable {G Γ G' L : Type} [Group G] [TopologicalSpace G] [Group Γ] [TopologicalSpace Γ] [Group G']
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

theorem GlobalTheory.CompanionTheory.IsoTypes.finiteDimensional_types_of_irred {R : Γ →* (L →L[ℂ] L)} (i : G →* Γ) (j : G' →* Γ)
    (hτ : IsUnitaryRep (R.comp i)) (hcomm : ∀ a b, i a * j b = j b * i a) (hdec : ∀ γ, ∃ a b, γ = i a * j b)
    {H X : Submodule ℂ L} (hH : IsIrredSubrep R H) (hXH : X ≤ H) (hX : IsSubrep (R.comp i) X)
    (hc : EnoughCompact hX.rep) {C V : Type} [Group C] [AddCommGroup V] [Module ℂ V] (e : C →* G)
    (τ : Representation ℂ C V)
    (hadm : ∀ (P : Type) [NormedAddCommGroup P] [InnerProductSpace ℂ P] [CompleteSpace P] (σ : G →* (P →L[ℂ] P)),
      IsUnitaryRep σ → IsTopIrreducible σ → FiniteDimensional ℂ ↥(⨆ (T : V →ₗ[ℂ] P)
        (_ : ∀ k w, T (τ k w) = σ (e k) (T w)), LinearMap.range T : Submodule ℂ P)) :
    FiniteDimensional ℂ ↥(⨆ (T : V →ₗ[ℂ] L)
      (_ : (∀ k w, T (τ k w) = R (i (e k)) (T w)) ∧ ∀ w, T w ∈ X), LinearMap.range T : Submodule ℂ L) := by sorry
