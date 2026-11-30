-- Prove2me | Theorems.hex_4b.hex_b1.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Bound_weight_le
-- name    : GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.weight_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:59.646172+00:00
-- url     : https://prove2.me/theorems/4bb1b6a3-2783-5f4f-ae6e-1e40202e5637
-- title:
--   Bound: weight le
-- statement:
--   The Bound construction uses the weight le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean#L214-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ArchimedeanOrbitalIntegralHuaBound.lean#L214-L250

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
import Theorems.hex_6c.hex_6e.Thm_GlobalTheory_CompanionTheory_SiegelND_Integ_Arch_Vol_weight_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound

theorem GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.weight_le (κ : Type) [Fintype κ] (L : ℕ) (C r s : ℝ) (u v : κ → ℝ) (hC : 1 ≤ C)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : ∀ k, 0 ≤ u k) (hv : ∀ k, 0 ≤ v k) (hur : ∀ k, u k ≤ r)
    (hvs : ∀ k, v k ≤ C * s) :
    ((1 + r) ^ (Fintype.card κ * L))⁻¹ * ((1 + s) ^ (Fintype.card κ * L))⁻¹ ≤
      (C ^ L) ^ Fintype.card κ * ∏ k, (((1 + u k) ^ L)⁻¹ * ((1 + v k) ^ L)⁻¹) := by sorry
