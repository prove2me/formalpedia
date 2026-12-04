-- Prove2me | Theorems.hex_65.hex_ea.Thm_GlobalTheory_CompanionTheory_ModelS_FDer_prod_zpow_eq
-- name    : GlobalTheory.CompanionTheory.ModelS.FDer.prod_zpow_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:32.064488+00:00
-- url     : https://prove2.me/theorems/65ea033c-8222-5a22-8af9-dcbfd7538fac
-- title:
--   FDer: prod zpow eq
-- statement:
--   The FDer construction uses the prod zpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionDerivativeAtOne.lean#L160-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionDerivativeAtOne.lean#L160-L165

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_ab.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOne
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS
open GlobalTheory.CompanionTheory.ModelS.FDer
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FDer.prod_zpow_eq {ι : Type*} (s : Finset ι) {u : ℂ} (hu : u ≠ 0) (e : ι → ℤ) :
    ∏ j ∈ s, u ^ e j = u ^ ∑ j ∈ s, e j := by sorry
