-- Prove2me | Theorems.hex_9a.hex_d4.Thm_GlobalTheory_CompanionTheory_IsoTypes_apply_ne_zero_of_inner_eq_integral
-- name    : GlobalTheory.CompanionTheory.IsoTypes.apply_ne_zero_of_inner_eq_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:54.088857+00:00
-- url     : https://prove2.me/theorems/9ad4d997-25ad-578b-aa1d-f0a7ee54c59b
-- title:
--   Iso Types: apply ne zero of inner eq integral
-- statement:
--   The Iso Types construction uses the apply ne zero of inner eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L139-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L139-L160

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
variable {G K : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : G →* (K →L[ℂ] K)}

theorem GlobalTheory.CompanionTheory.IsoTypes.apply_ne_zero_of_inner_eq_integral {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MeasurableSpace Γ]
    [OpensMeasurableSpace Γ] {μ : Measure Γ} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (hρ : IsUnitaryRep ρ) {p : Γ → G} (hp : Continuous p) (hp1 : p 1 = 1) {f : Γ → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) (h0 : 0 ≤ f) (h1 : f 1 ≠ 0) {A : K →L[ℂ] K} {v : K} (hv : v ≠ 0)
    (hpos : ∀ g, f g ≠ 0 → 0 < (⟪v, ρ (p g) v⟫_ℂ).re)
    (hA : ⟪v, A v⟫_ℂ = ∫ g, (f g : ℂ) * ⟪v, ρ (p g) v⟫_ℂ ∂μ) : A v ≠ 0 := by sorry
