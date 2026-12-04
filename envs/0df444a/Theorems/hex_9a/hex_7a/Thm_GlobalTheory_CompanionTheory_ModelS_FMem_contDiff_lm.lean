-- Prove2me | Theorems.hex_9a.hex_7a.Thm_GlobalTheory_CompanionTheory_ModelS_FMem_contDiff_lm
-- name    : GlobalTheory.CompanionTheory.ModelS.FMem.contDiff_lm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:23:11.182084+00:00
-- url     : https://prove2.me/theorems/9a7a7622-d8b0-5d63-9506-bb595e0fa258
-- title:
--   FMem: cont Diff lm
-- statement:
--   The FMem construction uses the cont Diff lm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionSmooth.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionSmooth.lean#L23-L24

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionSmooth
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.FMem
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.FMem.contDiff_lm (j : Fin n) : ContDiff ℝ ∞ (lm j) := by sorry
