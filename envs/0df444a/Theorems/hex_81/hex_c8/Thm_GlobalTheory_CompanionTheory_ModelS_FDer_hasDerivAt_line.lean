-- Prove2me | Theorems.hex_81.hex_c8.Thm_GlobalTheory_CompanionTheory_ModelS_FDer_hasDerivAt_line
-- name    : GlobalTheory.CompanionTheory.ModelS.FDer.hasDerivAt_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T13:23:44.122332+00:00
-- url     : https://prove2.me/theorems/81c834c7-e2cc-5f27-b839-c5833654bd96
-- title:
--   FDer: has Deriv At line
-- statement:
--   The FDer construction uses the has Deriv At line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionDerivativeAtOne.lean#L225-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InducedFunctionDerivativeAtOne.lean#L225-L237

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_ab.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionDerivativeAtOne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_df.hex_b4.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_hasDerivAt_line
import Theorems.hex_80.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hasDerivAt_line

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

theorem GlobalTheory.CompanionTheory.ModelS.FDer.hasDerivAt_line (L Y : ℤ) (c : ℂ) :
    HasDerivAt (fun t : ℝ => (1 + (t : ℂ) * c) ^ L * (1 + (t : ℂ) * conj c) ^ Y) (L * c + Y * conj c) 0 := by sorry
