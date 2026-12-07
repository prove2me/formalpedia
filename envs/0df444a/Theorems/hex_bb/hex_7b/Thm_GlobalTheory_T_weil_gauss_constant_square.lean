-- Prove2me | Theorems.hex_bb.hex_7b.Thm_GlobalTheory_T_weil_gauss_constant_square
-- name    : GlobalTheory.T.weil_gauss_constant_square
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:31:23.114481+00:00
-- url     : https://prove2.me/theorems/bb7b610d-511b-5f59-82e6-04175b1cf07e
-- title:
--   T: weil gauss constant square
-- statement:
--   The T construction uses the weil gauss constant square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquareStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeilGaussConstantSquareStatement.lean#L7-L8

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquare
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_69.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilGaussConstantSquareStatement
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weil_gauss_constant_square : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)] (χ : AddChar F Circle), Continuous χ → χ ≠ 1 → ∀ σ : E ≃ₐ[F] E, ∀ Φ ∈ SBE E, ∀ g : F → ℂ, g ∈ schwartzBruhat F → ∫ a, g a * ∫ u, (χ (a * Algebra.norm F u) : ℂ) * FTE E χ σ Φ u ∂muE E χ ∂selfDualMeasure χ = ∫ z, Φ z * localFourier (muE E χ) (chE E χ) (fun x : E => localFourier (selfDualMeasure χ) χ g (Algebra.norm F x)) (σ.symm z) ∂muE E χ := by sorry
