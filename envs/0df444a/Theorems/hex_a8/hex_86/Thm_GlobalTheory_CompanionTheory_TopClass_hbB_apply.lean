-- Prove2me | Theorems.hex_a8.hex_86.Thm_GlobalTheory_CompanionTheory_TopClass_hbB_apply
-- name    : GlobalTheory.CompanionTheory.TopClass.hbB_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:35:19.507143+00:00
-- url     : https://prove2.me/theorems/a8869d5f-ce8a-5037-8aa9-c135179727bd
-- title:
--   Top Class: hb B apply
-- statement:
--   The Top Class construction uses the hb B apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L54-L55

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

theorem GlobalTheory.CompanionTheory.TopClass.hbB_apply (p : Fin n × Fin n) : hbB n p = hb p := by sorry
