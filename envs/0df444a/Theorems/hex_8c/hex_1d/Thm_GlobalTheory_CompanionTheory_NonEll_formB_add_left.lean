-- Prove2me | Theorems.hex_8c.hex_1d.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_left
-- name    : GlobalTheory.CompanionTheory.NonEll.formB_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:49:48.95988+00:00
-- url     : https://prove2.me/theorems/8c1d6372-a873-4a7b-bdff-425ff3b672e7
-- title:
--   Non Ell: form B add left
-- statement:
--   The Non Ell construction uses the form B add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L61-L63

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NonEll.formB_add_left (D : GL (Fin n) ℂ) (x x' y : Fin n → ℂ) :
    formB D (x + x') y = formB D x y + formB D x' y := by sorry
