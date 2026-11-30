-- Prove2me | Theorems.hex_a0.hex_5a.Thm_GlobalTheory_CompanionTheory_WaveSpd_LocEnergy_dt_rho
-- name    : GlobalTheory.CompanionTheory.WaveSpd.LocEnergy.dt_rho
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:31:01.445352+00:00
-- url     : https://prove2.me/theorems/a05ae274-e34d-510d-9e7b-886ee2129da6
-- title:
--   Loc Energy: dt rho
-- statement:
--   The Loc Energy construction uses the dt rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyEstimateOfLengthFunction.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EnergyEstimateOfLengthFunction.lean#L44-L51

import Mathlib
import Definitions.hex_bd.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Rr
import Definitions.hex_63.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothTimeRightDerivativesCommuteStatement
import Definitions.hex_4b.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivIntegralCompactSupportStatement
import Definitions.hex_aa.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityTimeDerivativeStatement
import Definitions.hex_7a.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensitySmoothStatement
import Definitions.hex_8c.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyDensityPointwiseEstimateStatement
import Definitions.hex_c1.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EnergyEstimateOfLengthFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveSpd
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveSpd GlobalTheory.CompanionTheory.WaveSpd.LocEnergy
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem GlobalTheory.CompanionTheory.WaveSpd.LocEnergy.dt_rho {ℓ : Mat n → ℝ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) {u : ℝ → Mat n → W} (hu : Sm u)
    (C r s : ℝ) {y : Mat n} (hy : y ∈ GLs n) :
    dt (fun s y => cw ℓ χ C r s y * dens u s y) s y =
      deriv χ (ℓ y + C * s - r) * C * dens u s y + cw ℓ χ C r s y *
        (2 * ⟪dt (dt u) s y, dt u s y⟫_ℝ
          + (1 / 2) * ∑ p : Ix n, ⟪Rr (hm p) (dt u s) y, Rt (hm p) u s y⟫_ℝ
          + 2 * ⟪dt u s y, u s y⟫_ℝ) := by sorry
