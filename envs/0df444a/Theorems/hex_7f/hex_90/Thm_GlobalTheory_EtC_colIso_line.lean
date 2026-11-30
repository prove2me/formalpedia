-- Prove2me | Theorems.hex_7f.hex_90.Thm_GlobalTheory_EtC_colIso_line
-- name    : GlobalTheory.EtC.colIso_line
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:13:41.324971+00:00
-- url     : https://prove2.me/theorems/7f90e6f7-ab6a-5088-9bff-b4d55a5b95cb
-- title:
--   Et C: col Iso line
-- statement:
--   The Et C construction uses the col Iso line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L468-L471
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L468-L471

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

theorem GlobalTheory.EtC.colIso_line (P : PSh) {N : ℕ} (V₀ : disc.obj P ⟶ ofCat (glCat N)) :
    (colIso P V₀).hom ≫ pullback.snd V₀ (PGL.pr N) ≫ PGL.line N = ptimes.snd P (Fib N) ≫ Fib.line N := by sorry
