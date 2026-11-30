-- Prove2me | Theorems.hex_5e.hex_3a.Thm_GlobalTheory_CompanionTheory_RealCountG_InjG_dual_weight
-- name    : GlobalTheory.CompanionTheory.RealCountG.InjG.dual_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:15:09.030781+00:00
-- url     : https://prove2.me/theorems/5e3ac4b1-77eb-5394-916f-beae45ab174d
-- title:
--   Inj G: dual weight
-- statement:
--   The Inj G construction uses the dual weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteWeightsInvariantHom.lean#L74-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteWeightsInvariantHom.lean#L74-L120

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDualStatement
import Definitions.hex_74.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory.CompanionTheory.RealCount.InjHw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.InjG
variable {n : ℕ}
variable {E : KMod n} {G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ)}

theorem GlobalTheory.CompanionTheory.RealCountG.InjG.dual_weight (hG : IsDualFam E G) (μ : Fin n → ℤ) {v : E.V →L[ℂ] ℂ} (hv : v ∈ wtDual E μ) (a : Fin n) :
    G a a v = ((μ a : ℝ) : ℂ) • v := by sorry
