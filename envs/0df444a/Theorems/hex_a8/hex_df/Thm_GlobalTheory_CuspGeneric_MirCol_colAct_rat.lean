-- Prove2me | Theorems.hex_a8.hex_df.Thm_GlobalTheory_CuspGeneric_MirCol_colAct_rat
-- name    : GlobalTheory.CuspGeneric.MirCol.colAct_rat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:06:49.331495+00:00
-- url     : https://prove2.me/theorems/a8dff2b3-934e-5e0f-81d5-01651abe544a
-- title:
--   Mir Col: col Act rat
-- statement:
--   The Mir Col construction uses the col Act rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WhittakerCoefficientRationalMirabolicMul.lean#L146-L150

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageMapLatticeEquivStatement
import Definitions.hex_af.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerCoefficientRationalMirabolicMul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open GlobalTheory GlobalTheory.CuspGeneric
open GlobalTheory.CuspGeneric.MirCol
variable {E : Type} [Field E] [NumberField E] {a k : ℕ}

theorem GlobalTheory.CuspGeneric.MirCol.colAct_rat (γ : GL (Fin a) E) (c : UnipotentBlockColumnIndex a k k → E) :
    colAct (ratGL E a γ).val (fun t => algebraMap E (Ad E) (c t)) =
      fun t => algebraMap E (Ad E) (colAct γ.val c t) := by sorry
