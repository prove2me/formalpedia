-- Prove2me | Theorems.hex_da.hex_8c.Thm_GlobalTheory_CompanionTheory_RswPolar_rsec_real
-- name    : GlobalTheory.CompanionTheory.RswPolar.rsec_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:26:14.462488+00:00
-- url     : https://prove2.me/theorems/da8c52c2-e879-5344-92c0-dab517efc2e9
-- title:
--   Rsw Polar: rsec real
-- statement:
--   The Rsw Polar construction uses the rsec real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarPartIdentity.lean#L247-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarPartIdentity.lean#L247-L266

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_54.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaar
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarPartIdentity
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam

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

theorem GlobalTheory.CompanionTheory.RswPolar.rsec_real (hRS : RSec) {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p) {ψ : AddChar (AF D.host.F) ℂ}
    (hψ : IsCharAF D.host.F ψ) {b₀ : HermE D ρ} (hb : b₀.1.det ≠ 0) {χ : (AE D)ˣ →* Circle} (hχ : IsHeckeChar D χ)
    {θ : InfFam D} (hθ : IsInfFam θ) {Ω : G D p → Mx D ρ p → ℂ} (hΩ : IsTh ψ χ θ b₀ m.μ Ω)
    {H : G D n → ℝ≥0} (hH : IsHt H) {φ : G D n → ℂ} (hφ : Continuous φ) {s₀ : ℂ} (hlaw : IsLaw χ s₀ φ)
    (hρp : ρ < 2 * p) (g : G D n) :
    ContinuousOn (fun u : ℝ × G D p => Rsec M m ψ b₀ (fam H φ s₀ (u.1 : ℂ)) g Ω u.2)
      (Set.Icc ((p : ℝ) / 2) (p / 2 + 1) ×ˢ Set.univ) ∧
    ∀ σ ∈ Set.Icc ((p : ℝ) / 2) (p / 2 + 1), IsLaw 1 (σ : ℂ) (Rsec M m ψ b₀ (fam H φ s₀ (σ : ℂ)) g Ω) := by sorry
