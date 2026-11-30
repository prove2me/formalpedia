-- Prove2me | Theorems.hex_67.hex_d4.Thm_GlobalTheory_CompanionTheory_DegMoveProof_degMove_of
-- name    : GlobalTheory.CompanionTheory.DegMoveProof.degMove_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:57:35.334221+00:00
-- url     : https://prove2.me/theorems/67d4a875-57b0-5127-b5d2-6f461e5ed782
-- title:
--   Deg Move Proof: deg Move of
-- statement:
--   The Deg Move Proof construction uses the deg Move of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeUnderTranslation.lean#L163-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeUnderTranslation.lean#L163-L192

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegMoveProof
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}

theorem GlobalTheory.CompanionTheory.DegMoveProof.degMove_of : MulF → MulI → SzFin → FinSupp → DegBasisG → DegMove := by sorry
