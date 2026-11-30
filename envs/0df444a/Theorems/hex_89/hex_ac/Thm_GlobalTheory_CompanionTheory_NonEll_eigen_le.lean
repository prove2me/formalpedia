-- Prove2me | Theorems.hex_89.hex_ac.Thm_GlobalTheory_CompanionTheory_NonEll_eigen_le
-- name    : GlobalTheory.CompanionTheory.NonEll.eigen_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:36:42.663339+00:00
-- url     : https://prove2.me/theorems/89ac47d6-f8b5-58b6-9f59-2595b5926c04
-- title:
--   Non Ell: eigen le
-- statement:
--   The Non Ell construction uses the eigen le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L100-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L100-L102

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

theorem GlobalTheory.CompanionTheory.NonEll.eigen_le (D : GL (Fin n) ℂ) {P : ℂ → Prop} {μ : ℂ} (h : P μ) :
    (endN D).eigenspace μ ≤ eigSum D P := by sorry
