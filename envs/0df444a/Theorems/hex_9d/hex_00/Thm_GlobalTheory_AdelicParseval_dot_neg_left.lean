-- Prove2me | Theorems.hex_9d.hex_00.Thm_GlobalTheory_AdelicParseval_dot_neg_left
-- name    : GlobalTheory.AdelicParseval.dot_neg_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:08:06.439137+00:00
-- url     : https://prove2.me/theorems/9d003ebe-f31d-5316-a6aa-db6999c73e2e
-- title:
--   Adelic Parseval: dot neg left
-- statement:
--   The Adelic Parseval construction uses the dot neg left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParsevalContinuousPeriodicAdelicRationalQuotient.lean#L178-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ParsevalContinuousPeriodicAdelicRationalQuotient.lean#L178-L179

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_d2.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralFundamentalDomainEqMassMulAverage
import Definitions.hex_6c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageTranslateInvariant
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodicEqZeroOfFourierCoefficientsZero
import Definitions.hex_cc.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParsevalContinuousPeriodicAdelicRationalQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.AdelicParseval
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] {ψ : AddChar (Ad E) ℂ}

theorem GlobalTheory.AdelicParseval.dot_neg_left (ξ : ι → E) (x : ι → Ad E) : dot (-ξ) x = -dot ξ x := by sorry
