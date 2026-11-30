-- Prove2me | Theorems.hex_4c.hex_c9.Thm_GlobalTheory_EtC_twSigma_line
-- name    : GlobalTheory.EtC.twSigma_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:30.672231+00:00
-- url     : https://prove2.me/theorems/4cc9d9f6-4241-5fa4-989d-7aca6cf7da2e
-- title:
--   Et C: tw Sigma line
-- statement:
--   The Et C construction uses the tw Sigma line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L316-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L316-L318

import Mathlib
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockGLMap
import Definitions.hex_08.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanRangeMulVecLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.twSigma_line (E : Spc) {N : ℕ} (V : E ⟶ ofCat (glCat N)) :
    twSigma E V ≫ PGL.line N = bidiag.map (twLine E V) ≫ (bidiagConst _).hom := by sorry
