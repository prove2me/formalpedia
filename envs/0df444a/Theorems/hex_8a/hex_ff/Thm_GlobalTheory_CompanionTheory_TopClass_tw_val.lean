-- Prove2me | Theorems.hex_8a.hex_ff.Thm_GlobalTheory_CompanionTheory_TopClass_tw_val
-- name    : GlobalTheory.CompanionTheory.TopClass.tw_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:58.964595+00:00
-- url     : https://prove2.me/theorems/8aff7b63-e4c5-5e43-8c35-183017d77191
-- title:
--   Top Class: tw val
-- statement:
--   The Top Class construction uses the tw val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L94-L96

import Mathlib
import Definitions.hex_96.hex_24.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_DiscreteSeriesTopClasses_StTopClass
import Definitions.hex_b6.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceSingleMulSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopClass
open PositivityTheory.RgTw
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.TopClass.tw_val {k : G n} (hk : k ∈ KU n) (d : G n) : (tw k d).val = cjHom k.val (isUnit_det_G k) d.val := by sorry
