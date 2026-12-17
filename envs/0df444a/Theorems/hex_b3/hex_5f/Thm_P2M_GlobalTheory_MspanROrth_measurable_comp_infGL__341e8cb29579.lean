-- Prove2me | Theorems.hex_b3.hex_5f.Thm_P2M_GlobalTheory_MspanROrth_measurable_comp_infGL__341e8cb29579
-- name    : P2M_GlobalTheory_MspanROrth_measurable_comp_infGL__341e8cb29579
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:19:57.195161+00:00
-- url     : https://prove2.me/theorems/b35fef72-d7f4-5744-a10f-965b4dced392
-- title:
--   P2 M Global Theory Mspan ROrth measurable comp inf GL  341e8cb29579: P2 M Global Theory Mspan ROrth measurable comp inf GL  341e8cb29579
-- statement:
--   The P2 M Global Theory Mspan ROrth measurable comp inf GL  341e8cb29579 construction uses the P2 M Global Theory Mspan ROrth measurable comp inf GL  341e8cb29579 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurableCompInfGLProd.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MeasurableCompInfGLProd.lean#L44-L49

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Definitions.hex_93.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousColConvIntegrand
import Definitions.hex_5d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermAutomorphicFormIntegral
import Definitions.hex_5b.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurableCompInfGLProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host GlobalTheory.Published GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.Petersson
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.MspanROrth
open GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ} {ω : HChar E}

theorem P2M_GlobalTheory_MspanROrth_measurable_comp_infGL__341e8cb29579 {F : GA E a → ℂ} (hF : Continuous F) (g : GA E a) {X : Type} [MeasurableSpace X]
    {γ : X → GL (Fin a) (Cinf E)} (hγ : Measurable fun x => (γ x : Matrix (Fin a) (Fin a) (Cinf E))) :
    Measurable fun x => F (g * infGL E a (γ x)) := by sorry

alias «GlobalTheory».«MspanROrth».«measurable_comp_infGL'» := P2M_GlobalTheory_MspanROrth_measurable_comp_infGL__341e8cb29579
