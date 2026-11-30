-- Prove2me | Theorems.hex_53.hex_3f.Thm_GlobalTheory_CompanionTheory_NonEll_eq_zero_of_right
-- name    : GlobalTheory.CompanionTheory.NonEll.eq_zero_of_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:04:36.900491+00:00
-- url     : https://prove2.me/theorems/533f768b-93e5-5af5-afd1-e3b557a12d73
-- title:
--   Non Ell: eq zero of right
-- statement:
--   The Non Ell construction uses the eq zero of right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L80-L84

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

theorem GlobalTheory.CompanionTheory.NonEll.eq_zero_of_right (D : GL (Fin n) ℂ) (y : Fin n → ℂ) (h : ∀ x, formB D x y = 0) : y = 0 := by sorry
