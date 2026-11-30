-- Prove2me | Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
-- name    : GlobalTheory.SgSpan.form_smul_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:29:04.16411+00:00
-- url     : https://prove2.me/theorems/7d6405a6-9a7d-5cac-ba48-357cd9b5613e
-- title:
--   Sg Span: form smul left
-- statement:
--   The Sg Span construction uses the form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanEqTopOfSelfDual.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SpanEqTopOfSelfDual.lean#L9-L11

import Mathlib
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FullySplitStabilizers
import Definitions.hex_d8.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianMassFormula
import Definitions.hex_c0.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanEqTopOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.SgSpan

theorem GlobalTheory.SgSpan.form_smul_left {E : Type} [CommRing E] (σ : E →+* E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
    (a : E) (x y : Fin n → E) : form σ J (a • x) y = a * form σ J x y := by sorry
