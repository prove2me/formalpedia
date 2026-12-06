-- Prove2me | Theorems.hex_c3.hex_84.Thm_P2M_GlobalTheory_BKLim_ZNotRoot___apply_0f56a6a1b28a
-- name    : P2M_GlobalTheory_BKLim_ZNotRoot___apply_0f56a6a1b28a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:50:59.991718+00:00
-- url     : https://prove2.me/theorems/c384a04a-5b94-5045-bdba-eb5df52ab457
-- title:
--   P2 M Global Theory BKLim ZNot Root   apply 0f56a6a1b28a: P2 M Global Theory BKLim ZNot Root   apply 0f56a6a1b28a
-- statement:
--   The P2 M Global Theory BKLim ZNot Root   apply 0f56a6a1b28a construction uses the P2 M Global Theory BKLim ZNot Root   apply 0f56a6a1b28a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElemCyclotomicPeriodNotRootOfUnity.lean#L89-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsGaloisElemCyclotomicPeriodNotRootOfUnity.lean#L89-L89

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrobeniusPeriod
import Definitions.hex_67.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrimeUniformizerClass
import Definitions.hex_60.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BezoutEisensteinDerivativePrimePow
import Definitions.hex_99.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaAinfPeriodPowNeZeroStatement
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_c8.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOneAddPrimePowMulNotRootOfUnityStatement
import Definitions.hex_73.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootOfUnityPadicComplexMemRangeAlgClosureStatement
import Definitions.hex_db.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisMovesFlatByUnitRootStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_69.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElemCyclotomicPeriodNotRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.ZNotRoot
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem P2M_GlobalTheory_BKLim_ZNotRoot___apply_0f56a6a1b28a (x : Ainf l) : Θ l x = ((Per.θ l x : OC l) : ℂ_[l]) := by sorry

alias «GlobalTheory».«BKLim».«ZNotRoot».«Θ_apply» := P2M_GlobalTheory_BKLim_ZNotRoot___apply_0f56a6a1b28a
