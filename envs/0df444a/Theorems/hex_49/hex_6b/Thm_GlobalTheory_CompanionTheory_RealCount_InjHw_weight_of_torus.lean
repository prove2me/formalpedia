-- Prove2me | Theorems.hex_49.hex_6b.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_weight_of_torus
-- name    : GlobalTheory.CompanionTheory.RealCount.InjHw.weight_of_torus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:03:16.872664+00:00
-- url     : https://prove2.me/theorems/496b21ca-f294-5973-a2c3-1ab44a0eb04d
-- title:
--   Inj Hw: weight of torus
-- statement:
--   The Inj Hw construction uses the weight of torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumMemOfStable.lean#L103-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumMemOfStable.lean#L103-L150

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.InjHw
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)} {Kf : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.RealCount.InjHw.weight_of_torus (h : IsDerivK σ Kf) (μ : Fin n → ℤ) {v : V}
    (hv : ∀ (k : Matrix.unitaryGroup (Fin n) ℂ) (z : Fin n → ℂ), k.1 = diagonal z → σ k v = (∏ a, z a ^ μ a) • v)
    (a : Fin n) : Kf a a v = ((μ a : ℝ) : ℂ) • v := by sorry
