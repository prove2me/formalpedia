-- Prove2me | Theorems.hex_75.hex_af.Thm_GlobalTheory_CapelliIntertw_qdet_map
-- name    : GlobalTheory.CapelliIntertw.qdet_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:38:04.425634+00:00
-- url     : https://prove2.me/theorems/75af846d-9950-5116-b615-bedb275e8122
-- title:
--   Capelli Intertw: qdet map
-- statement:
--   The Capelli Intertw construction uses the qdet map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalQuantumDeterminantIntertwining.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AevalQuantumDeterminantIntertwining.lean#L8-L18

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalQuantumDeterminantIntertwining
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CapelliIntertw

theorem GlobalTheory.CapelliIntertw.qdet_map {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (f : A →ₐ[ℂ] B) {n : ℕ}
    (E : Fin n → Fin n → A) (u : ℂ) :
    f (Formalism.REAL.qdet E u) = Formalism.REAL.qdet (fun a b => f (E a b)) u := by sorry
