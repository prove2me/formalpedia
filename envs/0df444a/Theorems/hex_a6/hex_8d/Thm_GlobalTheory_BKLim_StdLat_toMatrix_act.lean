-- Prove2me | Theorems.hex_a6.hex_8d.Thm_GlobalTheory_BKLim_StdLat_toMatrix_act
-- name    : GlobalTheory.BKLim.StdLat.toMatrix_act
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:22:53.851862+00:00
-- url     : https://prove2.me/theorems/a68d405e-ce2a-560f-b678-1fc8ded1e4fc
-- title:
--   Std Lat: to Matrix act
-- statement:
--   The Std Lat construction uses the to Matrix act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinFrameSemistableBoundedJumps.lean#L77-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinFrameSemistableBoundedJumps.lean#L77-L91

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_0f.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsSemistable
import Definitions.hex_21.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineLatticePeriodsOnDisc
import Definitions.hex_38.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingCoreCrystallineDeRhamInvariants
import Definitions.hex_b9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameHeightOfJumpsLeStatement
import Definitions.hex_7f.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHodgeBasisDeRhamLatticeStatement
import Definitions.hex_44.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableSeedOfAcrisPeriodsStatement
import Definitions.hex_fb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTrivialCocycleCrystallinePeriodDataStatement
import Definitions.hex_86.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableLatticePeriodsAcrisStatement
import Definitions.hex_27.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistablePeriodsStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinFrameSemistableBoundedJumps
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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.StdLat
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BKLim.StdLat.toMatrix_act {Γ : Type} [Group Γ] {d : ℕ} (ρ : Γ →* GL (Fin d) ℤ_[l]) (g : Γ) :
    LinearMap.toMatrix (basis ρ) (basis ρ) (actT (lat ρ) g) = (ρ g).val := by sorry
