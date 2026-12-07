-- Prove2me | Theorems.hex_5c.hex_d1.Thm_GlobalTheory_CompanionTheory_SwEisTop_law_div
-- name    : GlobalTheory.CompanionTheory.SwEisTop.law_div
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:58:24.474616+00:00
-- url     : https://prove2.me/theorems/5cd1cf8b-f44d-5e5a-ba67-1b00a3b7acc3
-- title:
--   Sw Eis Top: law div
-- statement:
--   The Sw Eis Top construction uses the law div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinTopology.lean#L78-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinTopology.lean#L78-L102

import Mathlib
import Definitions.hex_42.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_IwasawaUnipotent_IwaU
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_de.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonAdjointHeckeOperatorEqDualLabel
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_72.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinTopology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open PositivityTheory.RgEis ResidueKilled.Tr PositivityTheory.Rg.SwEis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwEisTop

theorem GlobalTheory.CompanionTheory.SwEisTop.law_div {D : D7} {n : ℕ} {χ : (AE D)ˣ →* Circle} {G' : Type} [Group G'] [TopologicalSpace G']
    (Ψ : GlobalTheory.StdUnn.G D n ≃ₜ* G') (P' : Subgroup G') (η : G' → ℝ) (c : G' → ℂ)
    (hP : ∀ g, g ∈ GlobalTheory.StdUnn.P D n ↔ Ψ g ∈ P') (hleft : ∀ p ∈ P', ∀ g, η (p * g) = η p + η g)
    (hc : ∀ (g : GlobalTheory.StdUnn.G D n) (a : GL (Fin n) (AE D)), GlobalTheory.StdUnn.blkA (GlobalTheory.StdUnn.mat g) = a.1 →
      c (Ψ g) = χ (Matrix.GeneralLinearGroup.det a))
    {H : GlobalTheory.StdUnn.G D n → ℝ≥0} (hH : GlobalTheory.StdUnn.IsHeight H) (hexp : ∀ x, Real.exp (η (Ψ x)) = (H x : ℝ))
    {s₁ : ℂ} {φ : GlobalTheory.StdUnn.G D n → ℂ} (hφ : GlobalTheory.StdUnn.IsSection χ s₁ φ) :
    ∀ q ∈ GlobalTheory.StdUnn.P D n, ∀ g, φ (q * g) * Complex.exp (-(s₁ + (n : ℂ) / 2) * η (Ψ (q * g))) =
      c (Ψ q) * (φ g * Complex.exp (-(s₁ + (n : ℂ) / 2) * η (Ψ g))) := by sorry
