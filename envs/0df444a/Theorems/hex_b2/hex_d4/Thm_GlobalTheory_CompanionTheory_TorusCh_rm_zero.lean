-- Prove2me | Theorems.hex_b2.hex_d4.Thm_GlobalTheory_CompanionTheory_TorusCh_rm_zero
-- name    : GlobalTheory.CompanionTheory.TorusCh.rm_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:46:35.80308+00:00
-- url     : https://prove2.me/theorems/b2d4da68-7df1-58c5-b151-7ef10fd23596
-- title:
--   Torus Ch: rm zero
-- statement:
--   The Torus Ch construction uses the rm zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulEqOfRangeLe.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulEqOfRangeLe.lean#L120-L121

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_33.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsBasicFacts
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TorusCh
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.TorusCh.rm_zero : rm (0 : Matrix (Fin n) (Fin n) E) = 0 := by sorry
