-- Prove2me | Theorems.hex_79.hex_90.Thm_GlobalTheory_CompanionTheory_ResMu_tendsto_diff
-- name    : GlobalTheory.CompanionTheory.ResMu.tendsto_diff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:59:03.249166+00:00
-- url     : https://prove2.me/theorems/799023cf-d5cc-57bb-b496-a1dfe1416e3d
-- title:
--   Res Mu: tendsto diff
-- statement:
--   The Res Mu construction uses the tendsto diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean#L166-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallySmall.lean#L166-L194

import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_41.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallySmall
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}

theorem GlobalTheory.CompanionTheory.ResMu.tendsto_diff (hS : SphBound) (hp : 1 ≤ p) {H : G D p → ℝ≥0} (hH : IsHt H) {C : Set (G D p)} (hC : IsCompact C)
    (hcov : ∀ g, ∃ q ∈ P D p, ∃ c ∈ C, g = q * c) {S S' : ℝ → G D p → ℂ}
    (hc : ContinuousOn (fun u : ℝ × G D p => S u.1 u.2) (Icc ((p : ℝ) / 2) (p / 2 + 1) ×ˢ univ))
    (hc' : ContinuousOn (fun u : ℝ × G D p => S' u.1 u.2) (Icc ((p : ℝ) / 2) (p / 2 + 1) ×ˢ univ))
    (hl : ∀ σ ∈ Icc ((p : ℝ) / 2) (p / 2 + 1), IsLaw 1 (σ : ℂ) (S σ))
    (hl' : ∀ σ ∈ Icc ((p : ℝ) / 2) (p / 2 + 1), IsLaw 1 (σ : ℂ) (S' σ))
    (h0 : S ((p : ℝ) / 2) = S' ((p : ℝ) / 2)) :
    Tendsto (fun σ : ℝ => ((σ - p / 2 : ℝ) : ℂ) * (eisS (S σ) 1 - eisS (S' σ) 1)) (𝓝[>] ((p : ℝ) / 2)) (𝓝 0) := by sorry
