-- Prove2me | Theorems.hex_8c.hex_c7.Thm_GlobalTheory_BSP_RegularPeriodsFiltration_fil_nopole
-- name    : GlobalTheory.BSP.RegularPeriodsFiltration.fil_nopole
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:50:07.379001+00:00
-- url     : https://prove2.me/theorems/8cc7dea4-cd21-5d12-9222-af0515ad6522
-- title:
--   Regular Periods Filtration: fil nopole
-- statement:
--   The Regular Periods Filtration construction uses the fil nopole property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableSeedOfAcrisPeriods.lean#L52-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistableSeedOfAcrisPeriods.lean#L52-L145

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_0d.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeDiscPeriodDataOfAcrisPeriods
import Definitions.hex_e5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAcrisRingHomBoundedStatement
import Definitions.hex_9d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisFilDvdEisensteinPowOnDiscStatement
import Definitions.hex_01.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisDiscRingHomExtOfAinfStatement
import Definitions.hex_89.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPrimitiveTiltedRootOfUnityLocalPeriodRingsDataStatement
import Definitions.hex_53.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPowStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariantStatement
import Definitions.hex_c8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlusStatement
import Definitions.hex_16.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CanonicalAcrisToBdRPlusUniqueEquivariantApproxStatement
import Definitions.hex_0e.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLaws
import Definitions.hex_ff.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistableSeedOfAcrisPeriods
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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.RegularPeriodsFiltration
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.BSP.RegularPeriodsFiltration.fil_nopole (C : Core l) {d N k₀ : ℕ} (g : GQ l) (R Z Z' XA X'A κm : Matrix (Fin d) (Fin d) (Per.Acris l))
    (hZZ : Z * Z' = C.t ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) (Per.Acris l)))
    (hg : (C.t ^ N * (l : Per.Acris l) ^ k₀) • (R * Z.map (sigA g)) = sigA g C.t ^ N • (Z * κm))
    (hf1 : ∀ i j, C.j ((Z * XA) i j) ∈ Per.FilP l (2 * N))
    (hf2 : ∀ i j, C.j ((X'A * Z') i j) ∈ Per.FilP l (2 * N)) :
    ∀ i j, C.j ((X'A * κm * XA.map (sigA g)) i j) ∈ Per.FilP l (2 * N) := by sorry
