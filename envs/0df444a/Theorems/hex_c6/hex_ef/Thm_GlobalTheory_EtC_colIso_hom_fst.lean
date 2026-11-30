-- Prove2me | Theorems.hex_c6.hex_ef.Thm_GlobalTheory_EtC_colIso_hom_fst
-- name    : GlobalTheory.EtC.colIso_hom_fst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:19.433149+00:00
-- url     : https://prove2.me/theorems/c6ef5a7e-af64-582d-9ba4-f31cc3cb2367
-- title:
--   Et C: col Iso hom fst
-- statement:
--   The Et C construction uses the col Iso hom fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L463-L466
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L463-L466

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

theorem GlobalTheory.EtC.colIso_hom_fst (P : PSh) {N : ℕ} (V₀ : disc.obj P ⟶ ofCat (glCat N)) :
    (colIso P V₀).hom ≫ pullback.fst V₀ (PGL.pr N) = ptimes.fst P (Fib N) := by sorry
