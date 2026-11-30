-- Prove2me | Theorems.hex_af.hex_56.Thm_GlobalTheory_CompanionTheory_NonEll_formB_smul_right
-- name    : GlobalTheory.CompanionTheory.NonEll.formB_smul_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:04:41.075454+00:00
-- url     : https://prove2.me/theorems/af56c147-8153-5659-bbf3-bfe30fd493ef
-- title:
--   Non Ell: form B smul right
-- statement:
--   The Non Ell construction uses the form B smul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L57-L59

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

theorem GlobalTheory.CompanionTheory.NonEll.formB_smul_right (D : GL (Fin n) ℂ) (c : ℂ) (x y : Fin n → ℂ) :
    formB D x (c • y) = c * formB D x y := by sorry
