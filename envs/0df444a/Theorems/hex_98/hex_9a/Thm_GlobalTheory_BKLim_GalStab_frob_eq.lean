-- Prove2me | Theorems.hex_98.hex_9a.Thm_GlobalTheory_BKLim_GalStab_frob_eq
-- name    : GlobalTheory.BKLim.GalStab.frob_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:30:19.354027+00:00
-- url     : https://prove2.me/theorems/989a2ff6-3a67-5637-bd89-c0da77b8caed
-- title:
--   Gal Stab: frob eq
-- statement:
--   The Gal Stab construction uses the frob eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistablePeriodsBreuilKisinGaloisStable.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SemistablePeriodsBreuilKisinGaloisStable.lean#L103-L113

import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedOfPhiEquationDisc
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinAinfDiscIsDomainNormBounds
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasis
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDiscMaps
import Definitions.hex_6f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZero
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisin
import Definitions.hex_99.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfPrincipalIdealSaturatedClosedStatement
import Definitions.hex_23.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSemistableDiscCocycleStatement
import Definitions.hex_e0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDiscCocycleFrobeniusEquationStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_35.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemistablePeriodsBreuilKisinGaloisStable
import Theorems.hex_64.hex_97.Thm_GlobalTheory_BSP_CocycleFrob_frob_eq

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
open GlobalTheory GlobalTheory.BKLim GlobalTheory.BKLim.GalStab
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}

theorem GlobalTheory.BKLim.GalStab.frob_eq (bk : BK K) {τ : Ainf l} (hτ : bk.IsPer τ) {d : ℕ} (M N : ℕ) (Y : Matrix (Fin d) (Fin d) (Ainf l))
    (A A' : Matrix (Fin d) (Fin d) bk.S) (hA : A * A' = bk.E ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) bk.S))
    (hφ : bk.ev bk.E ^ N • Y.map WittVector.frobenius = bk.ev bk.E ^ M • (Y * A.map bk.ev))
    (hdet : (Y.map bk.iA).det ≠ 0) (g : GQ l) (G Φ : bk.DA bk.ρ₀ →+* bk.DA bk.ρ₀) (hG : IsDiscMap (Per.σA g) G)
    (hΦ : IsDiscMap WittVector.frobenius Φ) (w : (Ainf l)ˣ) (hw : Per.σA g (bk.ev bk.E) = bk.ev bk.E * w)
    (P : Matrix (Fin d) (Fin d) (Ainf l)) (hP : P.map WittVector.frobenius = P)
    (e : Matrix (Fin d) (Fin d) (bk.DA bk.ρ₀))
    (he : bk.iA (Per.σA g τ) ^ M • (Y.map bk.iA * e) = bk.iA τ ^ M • (P.map bk.iA * (Y.map (Per.σA g)).map bk.iA)) :
    bk.iS bk.E ^ (2 * N) • e =
      (((↑w⁻¹ : Ainf l) ^ N) • A.map bk.ev).map bk.iA * e.map Φ * ((A'.map bk.ev).map (Per.σA g)).map bk.iA := by sorry
