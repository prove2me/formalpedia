-- Prove2me | Theorems.hex_d7.hex_fc.Thm_GlobalTheory_CompanionTheory_IwaDecomp_img_mul
-- name    : GlobalTheory.CompanionTheory.IwaDecomp.img_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:03:47.092858+00:00
-- url     : https://prove2.me/theorems/d7fc81df-4696-5f77-be34-b5c13ec88f04
-- title:
--   Iwa Decomp: img mul
-- statement:
--   The Iwa Decomp construction uses the img mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIsometryFlagOfEquiv.lean#L73-L74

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

theorem GlobalTheory.CompanionTheory.IwaDecomp.img_mul (a b : GL (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ)) : img (a * b) W = img a (img b W) := by sorry
