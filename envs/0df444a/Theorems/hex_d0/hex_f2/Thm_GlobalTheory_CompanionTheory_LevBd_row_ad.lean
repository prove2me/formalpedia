-- Prove2me | Theorems.hex_d0.hex_f2.Thm_GlobalTheory_CompanionTheory_LevBd_row_ad
-- name    : GlobalTheory.CompanionTheory.LevBd.row_ad
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:55:02.953152+00:00
-- url     : https://prove2.me/theorems/d0f2ecda-6d65-5fdd-a6b1-a7984e4464b4
-- title:
--   Lev Bd: row ad
-- statement:
--   The Lev Bd construction uses the row ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L409-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviStabilityReal.lean#L409-L430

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

theorem GlobalTheory.CompanionTheory.LevBd.row_ad {lev : Fin n → ℕ} (hlev : Monotone lev) {p q : Fin n} (hpq : lev p = lev q) (r t : Bool) {a b : Fin n}
    (h : Sx lev a b) (Y : Module.End ℂ (Cq n V)) :
    (∑ k : Lt n, adCL r p q (t, ⟨(a, b), h.1⟩) k • (creL k * Y)) =
      (if q = a then cE lev (xor r t) p b * Y else 0) - (if b = p then cE lev (xor r t) a q * Y else 0) := by sorry
