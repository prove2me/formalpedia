-- Prove2me | Theorems.hex_da.hex_71.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locSub_mono
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.locSub_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:54:56.666202+00:00
-- url     : https://prove2.me/theorems/da71459b-f2ac-51f5-a583-074aaffdb6ef
-- title:
--   Loc Flag Pf: loc Sub mono
-- statement:
--   The Loc Flag Pf construction uses the loc Sub mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L74-L75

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.LocFlagPf.locSub_mono (v : InfinitePlace E) {W W' : Submodule E (Fin n → E)} (h : W ≤ W') : locSub v W ≤ locSub v W' := by sorry
