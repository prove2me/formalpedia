-- Prove2me | Theorems.hex_69.hex_5c.Thm_GlobalTheory_CompanionTheory_NonEll_formB_add_right
-- name    : GlobalTheory.CompanionTheory.NonEll.formB_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:36:19.807167+00:00
-- url     : https://prove2.me/theorems/695c7e28-ce48-5d9a-9c6a-5fbd8483e53d
-- title:
--   Non Ell: form B add right
-- statement:
--   The Non Ell construction uses the form B add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L65-L67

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

theorem GlobalTheory.CompanionTheory.NonEll.formB_add_right (D : GL (Fin n) ℂ) (x y y' : Fin n → ℂ) :
    formB D x (y + y') = formB D x y + formB D x y' := by sorry
