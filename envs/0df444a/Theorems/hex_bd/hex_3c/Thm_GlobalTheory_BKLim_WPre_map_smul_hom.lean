-- Prove2me | Theorems.hex_bd.hex_3c.Thm_GlobalTheory_BKLim_WPre_map_smul_hom
-- name    : GlobalTheory.BKLim.WPre.map_smul_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:17.555459+00:00
-- url     : https://prove2.me/theorems/bd3c139b-aded-539e-a8f5-c90f1810c19e
-- title:
--   WPre: map smul hom
-- statement:
--   The WPre construction uses the map smul hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinBasisOfSemistablePeriods.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinBasisOfSemistablePeriods.lean#L18-L20

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_4c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteHeightBreuilKisinLatticeSemistableStatement
import Definitions.hex_be.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodsGaloisFixingFlatStatement
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZero
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_0d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeDiscPeriodDataOfAcrisPeriods
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinBasisOfSemistablePeriods
import Theorems.hex_db.hex_5a.Thm_GlobalTheory_BSP_SeedAsm_map_smul_hom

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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.WPre

theorem GlobalTheory.BKLim.WPre.map_smul_hom {R S F : Type*} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] {m n : Type*}
    (f : F) (c : R) (M : Matrix m n R) : (c • M).map f = f c • M.map f := by sorry
