-- Prove2me | Theorems.hex_64.hex_98.Thm_P2M_GlobalTheory_LogFlatLam__Dp_alg_29f49aa11242
-- name    : P2M_GlobalTheory_LogFlatLam__Dp_alg_29f49aa11242
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:47:08.37947+00:00
-- url     : https://prove2.me/theorems/6498cc69-3a0f-5222-9c49-d156cf95fd12
-- title:
--   P2 M Global Theory Log Flat Lam  Dp alg 29f49aa11242: P2 M Global Theory Log Flat Lam  Dp alg 29f49aa11242
-- statement:
--   The P2 M Global Theory Log Flat Lam  Dp alg 29f49aa11242 construction uses the P2 M Global Theory Log Flat Lam  Dp alg 29f49aa11242 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLogUniformizerTiltBdRPlusCocycle.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsLogUniformizerTiltBdRPlusCocycle.lean#L63-L66

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_71.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EcoefQNormLe
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantLogSemistableToDeRham
import Definitions.hex_aa.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConstOfInvariantMod
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfProperties
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemDeRhamFiltrationIffXiPow
import Definitions.hex_3c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsData
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_3c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLogUniformizerTiltBdRPlusCocycle
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_48.hex_22.Thm_P2M_GlobalTheory_MemLoc_ActLaws__Dp_alg_1711af37580c
import Theorems.hex_12.hex_83.Thm_P2M_GlobalTheory_MemLoc_CrisUnique__Dp_alg_fe798eca1218
import Theorems.hex_20.hex_1a.Thm_P2M_GlobalTheory_MemLoc_FilLaws__Dp_alg_2dcec14907c5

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
open GlobalTheory GlobalTheory.LogFlatLam
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_LogFlatLam__Dp_alg_29f49aa11242 (g : GQ l) (a : Per.AinfP l) :
    Per.σDp g (algebraMap (Per.AinfP l) (Per.BdRp l) a) =
      algebraMap (Per.AinfP l) (Per.BdRp l) (Per.extP (Per.σA g) a) := by sorry

alias «GlobalTheory».«LogFlatLam».«σDp_alg» := P2M_GlobalTheory_LogFlatLam__Dp_alg_29f49aa11242
