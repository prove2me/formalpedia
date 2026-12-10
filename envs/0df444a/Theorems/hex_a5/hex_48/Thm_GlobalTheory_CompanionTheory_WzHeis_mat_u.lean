-- Prove2me | Theorems.hex_a5.hex_48.Thm_GlobalTheory_CompanionTheory_WzHeis_mat_u
-- name    : GlobalTheory.CompanionTheory.WzHeis.mat_u
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T12:35:50.23596+00:00
-- url     : https://prove2.me/theorems/a54869b4-f022-56db-bfc1-8a3e2cc11a29
-- title:
--   Wz Heis: mat u
-- statement:
--   The Wz Heis construction uses the mat u property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefficientUnipotentLeviInvariance.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CoefficientUnipotentLeviInvariance.lean#L85-L90

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_a6.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NondegenerateCharacterCellFactorization
import Definitions.hex_07.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoefficientUnipotentLeviInvariance
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WzHeis
variable {D : D7} {n ρ p : ℕ}
open GlobalTheory.StdUnn.Model GlobalTheory.StdUnn.LeftInvSect
variable {hn : ρ + p = n} (M : Maps D hn)

theorem GlobalTheory.CompanionTheory.WzHeis.mat_u (g₁ : G D p) (b : Mx D p p) (hg : mat g₁ = blk4 1 b 0 1) (x₀ : Mx D ρ p) :
    mat (M.nzx 0 x₀ * M.emb g₁) = blk4 1 (bl hn 0 x₀ (adj x₀) b) 0 1 := by sorry
