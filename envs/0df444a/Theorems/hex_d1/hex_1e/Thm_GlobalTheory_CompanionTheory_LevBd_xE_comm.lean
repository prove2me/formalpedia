-- Prove2me | Theorems.hex_d1.hex_1e.Thm_GlobalTheory_CompanionTheory_LevBd_xE_comm
-- name    : GlobalTheory.CompanionTheory.LevBd.xE_comm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:04.69766+00:00
-- url     : https://prove2.me/theorems/d11e127d-f058-56ed-92e2-395e77b18570
-- title:
--   Lev Bd: x E comm
-- statement:
--   The Lev Bd construction uses the x E comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L295-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L295-L311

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

theorem GlobalTheory.CompanionTheory.LevBd.xE_comm {E1 E2 : Fin n → Fin n → Module.End ℂ V} (hE : IsPairA E1 E2) (r : Bool) (p q : Fin n) (s : Bool)
    (a b : Fin n) :
    xE E1 E2 r p q * xE E1 E2 s a b - xE E1 E2 s a b * xE E1 E2 r p q =
      (if q = a then xE E1 E2 (xor r s) p b else 0) - (if b = p then xE E1 E2 (xor r s) a q else 0) := by sorry
