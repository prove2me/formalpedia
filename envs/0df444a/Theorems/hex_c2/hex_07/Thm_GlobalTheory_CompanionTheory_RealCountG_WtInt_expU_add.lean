-- Prove2me | Theorems.hex_c2.hex_07.Thm_GlobalTheory_CompanionTheory_RealCountG_WtInt_expU_add
-- name    : GlobalTheory.CompanionTheory.RealCountG.WtInt.expU_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:06:10.037124+00:00
-- url     : https://prove2.me/theorems/c207dd5d-926f-5087-809a-089f809ea87c
-- title:
--   Wt Int: exp U add
-- statement:
--   The Wt Int construction uses the exp U add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightOfUnitaryDerivative.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HighestWeightOfUnitaryDerivative.lean#L17-L22

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_d7.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightOfUnitaryDerivative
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCount.InjHw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.WtInt
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCountG.WtInt.expU_add (X : Matrix (Fin n) (Fin n) ℂ) (hX : Xᴴ = -X) (s t : ℝ) :
    expU X hX (s + t) = expU X hX s * expU X hX t := by sorry
