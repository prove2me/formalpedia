-- Prove2me | Theorems.hex_b0.hex_31.Thm_GlobalTheory_CompanionTheory_RswPolar_fj_eq
-- name    : GlobalTheory.CompanionTheory.RswPolar.fj_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:23:49.235947+00:00
-- url     : https://prove2.me/theorems/b031f216-3a85-5fd2-b7e6-8e748b759dce
-- title:
--   Rsw Polar: fj eq
-- statement:
--   The Rsw Polar construction uses the fj eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarPartIdentity.lean#L95-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarPartIdentity.lean#L95-L126

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_54.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaar
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarPartIdentity
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_d4.hex_49.Thm_GlobalTheory_IdemModTwo_fj_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswPolar
variable {D : D7} {n ρ p : ℕ}

theorem GlobalTheory.CompanionTheory.RswPolar.fj_eq (hFJ : FJEis) (hRS : RSec) (hEH : EisHol) (hId : RightId) (hCf : CfFJ)
    {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ)
    {b₀ : HermE D ρ} (hb : b₀.1.det ≠ 0) {χ χ' : (AE D)ˣ →* Circle} (hχ : IsHeckeChar D χ) (hχ' : IsHeckeChar D χ')
    {θ : InfFam D} (hθ : IsInfFam θ) {Ω : G D p → Mx D ρ p → ℂ} (hΩ : IsTh ψ χ' θ b₀ m.μ Ω)
    {H : G D n → ℝ≥0} (hH : IsHt H) {φ : G D n → ℂ} (hφ : Continuous φ) {s₀ : ℂ} (hlaw : IsLaw χ s₀ φ)
    {U : Set ℂ} {d : Polynomial ℂ} {E : ℂ → G D n → ℂ} {σ : ℝ} (hc : IsCont H φ s₀ U d E σ)
    {ε : ℝ} (hrad : IsRad U d s₀ ε) (g : G D n) :
    DifferentiableOn ℂ (fun z => FJ M m ψ b₀ (E z) g (Ω 1)) U ∧
    DifferentiableOn ℂ (fun z => eisS (Rsec M m ψ b₀ (fam H φ s₀ z) g Ω) 1)
      {z : ℂ | max (((ρ : ℝ) - p) / 2) ((p : ℝ) / 2) < z.re} ∧
    ∀ z ∈ U, max (((ρ : ℝ) - p) / 2) ((p : ℝ) / 2) < z.re →
      FJ M m ψ b₀ (E z) g (Ω 1) = d.eval z * eisS (Rsec M m ψ b₀ (fam H φ s₀ z) g Ω) 1 := by sorry
