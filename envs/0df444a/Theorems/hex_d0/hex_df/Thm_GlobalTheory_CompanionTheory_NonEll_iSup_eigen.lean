-- Prove2me | Theorems.hex_d0.hex_df.Thm_GlobalTheory_CompanionTheory_NonEll_iSup_eigen
-- name    : GlobalTheory.CompanionTheory.NonEll.iSup_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:42.428817+00:00
-- url     : https://prove2.me/theorems/d0dfe276-8297-5e27-85c3-deece58672b9
-- title:
--   Non Ell: i Sup eigen
-- statement:
--   The Non Ell construction uses the i Sup eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L115-L122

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

theorem GlobalTheory.CompanionTheory.NonEll.iSup_eigen (D : GL (Fin n) ℂ) (hs : (nrmC D).val.charpoly.Separable) :
    ⨆ μ, (endN D).eigenspace μ = ⊤ := by sorry
