-- Prove2me | Theorems.hex_a1.hex_4a.Thm_GlobalTheory_CompanionTheory_LevBd_D_comm_bd
-- name    : GlobalTheory.CompanionTheory.LevBd.D_comm_bd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:55:06.253455+00:00
-- url     : https://prove2.me/theorems/a14ad32b-9e6d-573d-9c57-362db8d4d033
-- title:
--   Lev Bd: D comm bd
-- statement:
--   The Lev Bd construction uses the D comm bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L450-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L450-L473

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
open PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevBd.D_comm_bd {lev : Fin n → ℕ} (hlev : Monotone lev) {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (hE : IsPairA E1 E2) {p q : Fin n} (hpq : lev p = lev q) (r : Bool) :
    (lE E1 E2 r p q + adLL lev r p q) * bdL (inUU lev) E1 E2 =
      bdL (inUU lev) E1 E2 * (lE E1 E2 r p q + adLL lev r p q) := by sorry
