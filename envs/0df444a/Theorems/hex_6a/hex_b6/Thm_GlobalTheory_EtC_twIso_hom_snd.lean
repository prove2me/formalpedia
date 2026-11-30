-- Prove2me | Theorems.hex_6a.hex_b6.Thm_GlobalTheory_EtC_twIso_hom_snd
-- name    : GlobalTheory.EtC.twIso_hom_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:14:04.991755+00:00
-- url     : https://prove2.me/theorems/6ab69a66-88fc-5a1c-8004-857406dfd62e
-- title:
--   Et C: tw Iso hom snd
-- statement:
--   The Et C construction uses the tw Iso hom snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L379-L381
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanRangeMulVecLe.lean#L379-L381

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

theorem GlobalTheory.EtC.twIso_hom_snd (E : Spc) {N : ℕ} (V : E ⟶ ofCat (glCat N)) :
    (twIso E V).hom ≫ pullback.snd V (PGL.pr N) = twSigma E V := by sorry
