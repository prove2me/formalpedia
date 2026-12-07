-- Prove2me | Theorems.hex_80.hex_66.Thm_GlobalTheory_CompanionTheory_BZRes_two_orbits
-- name    : GlobalTheory.CompanionTheory.BZRes.two_orbits
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:51:36.23078+00:00
-- url     : https://prove2.me/theorems/80668602-798c-5334-b3c6-6b2cf951be73
-- title:
--   BZRes: two orbits
-- statement:
--   The BZRes construction uses the two orbits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueSequenceHolds.lean#L127-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueSequenceHolds.lean#L127-L224

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_98.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionConstructedFromDoubleCosetStatement
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionFromCompactDataStatement
import Definitions.hex_6c.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTransversalDoubleCosetStatement
import Definitions.hex_7c.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportInducedFunctionClosedStatement
import Definitions.hex_29.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquivStatement
import Definitions.hex_e7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquivStatement
import Definitions.hex_8c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDoubleCosetCriterionStatement
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterionStatement
import Definitions.hex_d1.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCellStatement
import Definitions.hex_f4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellStatement
import Definitions.hex_49.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicClosedStatement
import Definitions.hex_bf.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolicStatement
import Definitions.hex_cc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellInducingCharacterStatement
import Definitions.hex_c0.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellInducingCharacterStatement
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothParabolicInductionProductStatement
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W₀ W₁ W₂ : Type} [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

theorem GlobalTheory.CompanionTheory.BZRes.two_orbits [NonarchimedeanGroup G] {Q P : Subgroup G} {w : G}
    (h1 : LocSec Q P 1) (hw : LocSec Q P w) (hP : IsClosed (P : Set G))
    (B₀ : Set G) (hB : IsCompact B₀) (hB1 : B₀ ∈ 𝓝 (1 : G))
    (K₀ : Set G) (hK₀ : IsCompact K₀) (hIw : ∀ g : G, ∃ q ∈ Q, ∃ c ∈ K₀, g = q * c)
    (hcov : ∀ g : G, g ∈ dcos Q P 1 ∨ g ∈ dcos Q P w) (hcl : IsClosed (dcos Q P 1))
    (hdis : Disjoint (dcos Q P 1) (dcos Q P w))
    (σ : Representation ℂ Q W₀) (hσ : IsSmooth σ)
    (H₁ : Subgroup P) (hH₁ : ∀ p : P, p ∈ H₁ ↔ (1 : G) * (p : G) * (1 : G)⁻¹ ∈ Q)
    (τ₁ : Representation ℂ H₁ W₁) (E₁ : W₀ ≃ₗ[ℂ] W₁)
    (hE₁ : ∀ (h : H₁) (hq : (1 : G) * ((h : P) : G) * (1 : G)⁻¹ ∈ Q) (v : W₀), τ₁ h (E₁ v) = E₁ (σ ⟨_, hq⟩ v))
    (H₂ : Subgroup P) (hH₂ : ∀ p : P, p ∈ H₂ ↔ w * (p : G) * w⁻¹ ∈ Q)
    (τ₂ : Representation ℂ H₂ W₂) (E₂ : W₀ ≃ₗ[ℂ] W₂)
    (hE₂ : ∀ (h : H₂) (hq : w * ((h : P) : G) * w⁻¹ ∈ Q) (v : W₀), τ₂ h (E₂ v) = E₂ (σ ⟨_, hq⟩ v)) :
    ∃ S : Subrepresentation ((smInd Q σ).comp P.subtype),
      Nonempty ((subQuot S ⊥).Equiv (cInd H₂ τ₂)) ∧ Nonempty ((subQuot ⊤ S).Equiv (cInd H₁ τ₁)) := by sorry
