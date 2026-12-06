-- Prove2me | Theorems.hex_88.hex_b5.Thm_GlobalTheory_BKLim_BetaUniq_step
-- name    : GlobalTheory.BKLim.BetaUniq.step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:37:25.193902+00:00
-- url     : https://prove2.me/theorems/88b58cc9-6c41-590c-85f0-64563d12e851
-- title:
--   Beta Uniq: step
-- statement:
--   The Beta Uniq construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBetaUniqueModEPow.lean#L49-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinBetaUniqueModEPow.lean#L49-L81

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinImagePowIdealAinfPropertiesStatement
import Definitions.hex_9a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisElemCyclotomicPeriodNotRootOfUnityStatement
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Definitions.hex_e6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaBdRPlusSurjectiveKerUnitsEquivariant
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_61.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinBetaUniqueModEPow
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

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
noncomputable section
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.BetaUniq
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)

theorem GlobalTheory.BKLim.BetaUniq.step {d : ℕ} (g : ↥(GK K)) (w : Ainf l)
    (hw : Per.σA (g : GQ l) (bk.ev bk.E) = bk.ev bk.E * w)
    (hwi : ∀ i : ℕ, 1 ≤ i → Per.θ l w ^ i ≠ 1)
    (P : Fin d → Fin d → Ainf l) (hP : ∀ a c, Per.θ l (P a c) = if a = c then 1 else 0)
    (m i : ℕ) (hi : 1 ≤ i) (him : i < m) (δ : Fin d → Fin d → bk.S)
    (hδ : ∀ a b, bk.ev bk.E ^ m ∣ ∑ c, P a c * Per.σA (g : GQ l) (bk.ev (δ c b)) - bk.ev (δ a b))
    (hdiv : ∀ a b, bk.E ^ i ∣ δ a b) : ∀ a b, bk.E ^ (i + 1) ∣ δ a b := by sorry
