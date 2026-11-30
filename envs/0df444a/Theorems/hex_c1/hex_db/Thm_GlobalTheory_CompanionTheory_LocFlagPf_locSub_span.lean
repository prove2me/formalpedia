-- Prove2me | Theorems.hex_c1.hex_db.Thm_GlobalTheory_CompanionTheory_LocFlagPf_locSub_span
-- name    : GlobalTheory.CompanionTheory.LocFlagPf.locSub_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:03:11.452825+00:00
-- url     : https://prove2.me/theorems/c1db48af-3769-5f58-960d-9352387b2446
-- title:
--   Loc Flag Pf: loc Sub span
-- statement:
--   The Loc Flag Pf construction uses the loc Sub span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L77-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DetOneAddOfSq.lean#L77-L94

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

theorem GlobalTheory.CompanionTheory.LocFlagPf.locSub_span (v : InfinitePlace E) (S : Set (Fin n → E)) :
    locSub v (Submodule.span E S) = Submodule.span ℂ (vm v.embedding '' S) := by sorry
