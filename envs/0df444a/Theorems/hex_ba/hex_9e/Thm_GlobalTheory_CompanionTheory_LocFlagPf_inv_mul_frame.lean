-- Prove2me | Theorems.hex_ba.hex_9e.Thm_GlobalTheory_CompanionTheory_LocFlagPf_inv_mul_frame
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.inv_mul_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:04.437361+00:00
-- url     : https://prove2.me/theorems/ba9ec3d7-6cf8-506b-872a-f664b2f9173b
-- title:
--   Loc Flag Pf: inv mul frame
-- statement:
--   The Loc Flag Pf construction uses the inv mul frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L180-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L180-L197

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_d0.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneAddOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocFlagPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.inv_mul_frame (M : Matrix (Fin n) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ) (hLM : L * M = 1)
    (X Yi : Matrix (Fin n) (Fin n) ℂ) (N : Matrix (Fin k) (Fin k) ℂ) (hY : Yi * (1 + X) = 1)
    (hXM : X * M = M * N) (hXX : X * (X * M) = 0) : N * N = 0 ∧ Yi * M = M * (1 + -N) := by sorry
