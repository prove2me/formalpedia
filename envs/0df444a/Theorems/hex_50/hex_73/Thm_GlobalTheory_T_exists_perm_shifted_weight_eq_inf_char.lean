-- Prove2me | Theorems.hex_50.hex_73.Thm_GlobalTheory_T_exists_perm_shifted_weight_eq_inf_char
-- name    : GlobalTheory.T.exists_perm_shifted_weight_eq_inf_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:25:00.20318+00:00
-- url     : https://prove2.me/theorems/50731c71-a325-5023-b007-08b6056c80ab
-- title:
--   T: exists perm shifted weight eq inf char
-- statement:
--   The T construction uses the exists perm shifted weight eq inf char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermShiftedWeightEqInfCharStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPermShiftedWeightEqInfCharStatement.lean#L12-L13

import Mathlib
import Definitions.hex_c6.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermShiftedWeightEqInfChar
import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_17.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermShiftedWeightEqInfCharStatement
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_perm_shifted_weight_eq_inf_char : ∀ (n : ℕ) (lam : Fin n → ℤ) (lev : Fin n → ℕ), IsLev lam lev → ∃ σ : Equiv.Perm (Fin n), ∀ a : Fin n, (GlobalTheory.CompanionTheory.ModelS.yZ lam lev a : ℂ) + ((n : ℂ) - 1) / 2 - ((a : ℕ) : ℂ) = infOf lam false (σ a) := by sorry
