-- Prove2me | Theorems.hex_5b.hex_b2.Thm_GlobalTheory_CompanionTheory_IsoTypes_commute_of_inner_eq_integral
-- name    : GlobalTheory.CompanionTheory.IsoTypes.commute_of_inner_eq_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:23:29.376314+00:00
-- url     : https://prove2.me/theorems/5bb24df5-c0b7-52f2-9dfa-d89fcc7eb6d4
-- title:
--   Iso Types: commute of inner eq integral
-- statement:
--   The Iso Types construction uses the commute of inner eq integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalKTypeFinite.lean#L131-L137

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_2d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryKTypeFiniteStatement
import Definitions.hex_19.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalConvolutionCompactStatement
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
import Definitions.hex_6a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNonnegBump
import Definitions.hex_1b.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalKTypeFinite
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

theorem GlobalTheory.CompanionTheory.IsoTypes.commute_of_inner_eq_integral {Γ : Type} [MeasurableSpace Γ] {μ : Measure Γ} {p : Γ → G} {f : Γ → ℂ}
    {A : K →L[ℂ] K} (hA : ∀ y x, ⟪y, A x⟫_ℂ = ∫ g, f g * ⟪y, ρ (p g) x⟫_ℂ ∂μ) {S : K →L[ℂ] K}
    (hS : S ∈ homIn ρ ρ ⊤) (x : K) : A (S x) = S (A x) := by sorry
