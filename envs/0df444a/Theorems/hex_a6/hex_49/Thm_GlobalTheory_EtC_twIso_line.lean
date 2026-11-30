-- Prove2me | Theorems.hex_a6.hex_49.Thm_GlobalTheory_EtC_twIso_line
-- name    : GlobalTheory.EtC.twIso_line
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:08.274134+00:00
-- url     : https://prove2.me/theorems/a6496830-6f77-50d6-b77c-a889a26a8c49
-- title:
--   Et C: tw Iso line
-- statement:
--   The Et C construction uses the tw Iso line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L383-L386
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L383-L386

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

theorem GlobalTheory.EtC.twIso_line (E : Spc) {N : ℕ} (V : E ⟶ ofCat (glCat N)) :
    (twIso E V).hom ≫ pullback.snd V (PGL.pr N) ≫ PGL.line N = bidiag.map (twLine E V) ≫ (bidiagConst _).hom := by sorry
