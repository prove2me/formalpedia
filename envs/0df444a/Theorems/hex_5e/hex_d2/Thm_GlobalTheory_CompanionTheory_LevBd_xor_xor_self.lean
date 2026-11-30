-- Prove2me | Theorems.hex_5e.hex_d2.Thm_GlobalTheory_CompanionTheory_LevBd_xor_xor_self
-- name    : GlobalTheory.CompanionTheory.LevBd.xor_xor_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:15.182746+00:00
-- url     : https://prove2.me/theorems/5ed2c79c-32a8-5fe0-83da-959ddd55aac9
-- title:
--   Lev Bd: xor xor self
-- statement:
--   The Lev Bd construction uses the xor xor self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L19-L19

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_c3.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviStabilityReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevBd
variable {R ι : Type*} [Ring R] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.LevBd.xor_xor_self (r t : Bool) : xor r (xor r t) = t := by sorry
