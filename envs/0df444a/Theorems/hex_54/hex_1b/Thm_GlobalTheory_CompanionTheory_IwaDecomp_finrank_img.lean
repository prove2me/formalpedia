-- Prove2me | Theorems.hex_54.hex_1b.Thm_GlobalTheory_CompanionTheory_IwaDecomp_finrank_img
-- name    : GlobalTheory.CompanionTheory.IwaDecomp.finrank_img
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:28:25.517585+00:00
-- url     : https://prove2.me/theorems/541bc243-d87b-50c8-89b6-10250da77240
-- title:
--   Iwa Decomp: finrank img
-- statement:
--   The Iwa Decomp construction uses the finrank img property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L86-L88

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f2.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsometryFlagOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module PositivityTheory.Rg.BcB
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDecomp
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.IwaDecomp.finrank_img (g : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) : finrank ℂ (img g W) = finrank ℂ W := by sorry
