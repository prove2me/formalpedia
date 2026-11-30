-- Prove2me | Theorems.hex_88.hex_8a.Thm_GlobalTheory_CompanionTheory_NonEll_mem_perpD_iff
-- name    : GlobalTheory.CompanionTheory.NonEll.mem_perpD_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:04:27.203763+00:00
-- url     : https://prove2.me/theorems/888a46d8-028e-58af-b1b8-206b1a2cffc8
-- title:
--   Non Ell: mem perp D iff
-- statement:
--   The Non Ell construction uses the mem perp D iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L19-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L19-L31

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

theorem GlobalTheory.CompanionTheory.NonEll.mem_perpD_iff (D : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) (y : Fin n → ℂ) :
    y ∈ perpD (starRingEnd ℂ) D W ↔ ∀ x ∈ W, formB D x y = 0 := by sorry
