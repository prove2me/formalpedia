-- Prove2me | Theorems.hex_a5.hex_64.Thm_GlobalTheory_CompanionTheory_TopClass_hbB_repr
-- name    : GlobalTheory.CompanionTheory.TopClass.hbB_repr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:35:25.859878+00:00
-- url     : https://prove2.me/theorems/a56413fa-ca98-5236-b1eb-3180cd445e57
-- title:
--   Top Class: hb B repr
-- statement:
--   The Top Class construction uses the hb B repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceSingleMulSingle.lean#L57-L59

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

theorem GlobalTheory.CompanionTheory.TopClass.hbB_repr (X : Mat n) (q : Fin n × Fin n) : (hbB n).repr X q = trace (X * hb q) := by sorry
