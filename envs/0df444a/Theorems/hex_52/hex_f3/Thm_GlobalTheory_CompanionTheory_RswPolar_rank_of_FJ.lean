-- Prove2me | Theorems.hex_52.hex_f3.Thm_GlobalTheory_CompanionTheory_RswPolar_rank_of_FJ
-- name    : GlobalTheory.CompanionTheory.RswPolar.rank_of_FJ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:27:06.705589+00:00
-- url     : https://prove2.me/theorems/52f3ccce-f00f-501f-83e1-99b1fcf29037
-- title:
--   Rsw Polar: rank of FJ
-- statement:
--   The Rsw Polar construction uses the rank of FJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarPartIdentity.lean#L128-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarPartIdentity.lean#L128-L146

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_54.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableSchwartzAHaar
import Definitions.hex_de.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarPartIdentity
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

theorem GlobalTheory.CompanionTheory.RswPolar.rank_of_FJ (hPB : PcBound) (hTh : ThTotal) (hPc : PcFc)
    {hn : ρ + p = n} (M : Maps D hn) (m : Meas D ρ p) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ)
    {χ' : (AE D)ˣ →* Circle} (hχ' : IsHeckeChar D χ') (hres : ResEta D χ' ρ) (h0 : ρ = 0 → χ' = 1)
    {θ : InfFam D} (hθ : IsInfFam θ) {F : G D n → ℂ} (hF : Continuous F) (hl : LeftInv (GF D n) F)
    (hv : ∀ b₀ : HermE D ρ, IsDiagInv b₀ → ∀ Ω, IsTh ψ χ' θ b₀ m.μ Ω → ∀ g, FJ M m ψ b₀ F g (Ω 1) = 0) :
    RankLT ψ F ρ := by sorry
