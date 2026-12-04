-- Prove2me | Theorems.hex_d6.hex_af.Thm_GlobalTheory_CompanionTheory_ModelS_ReversedBlocks_lev_rf
-- name    : GlobalTheory.CompanionTheory.ModelS.ReversedBlocks.lev_rf
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:23:11.58957+00:00
-- url     : https://prove2.me/theorems/d6afe7a7-de2b-58e7-8d03-889affc2f98d
-- title:
--   Reversed Blocks: lev rf
-- statement:
--   The Reversed Blocks construction uses the lev rf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermShiftedWeightEqInfChar.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermShiftedWeightEqInfChar.lean#L54-L61

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_3d.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LowerIff
import Definitions.hex_c6.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermShiftedWeightEqInfChar
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ModelS GlobalTheory.CompanionTheory.ModelS.ReversedBlocks
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ModelS.ReversedBlocks.lev_rf {lev : Fin n → ℕ} (hm : Monotone lev) (a : Fin n) : lev (rf hm a) = lev a := by sorry
