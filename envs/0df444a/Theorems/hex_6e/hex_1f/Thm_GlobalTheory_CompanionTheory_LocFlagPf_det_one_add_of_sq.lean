-- Prove2me | Theorems.hex_6e.hex_1f.Thm_GlobalTheory_CompanionTheory_LocFlagPf_det_one_add_of_sq
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.det_one_add_of_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:03:04.475143+00:00
-- url     : https://prove2.me/theorems/6e1f5d39-9427-5f31-af9e-fa476f9c87c5
-- title:
--   Loc Flag Pf: det one add of sq
-- statement:
--   The Loc Flag Pf construction uses the det one add of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L156-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L156-L170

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

theorem GlobalTheory.CompanionTheory.LocFlagPf.det_one_add_of_sq (N : Matrix (Fin k) (Fin k) ℂ) (hN : N * N = 0) : (1 + N).det = 1 := by sorry
