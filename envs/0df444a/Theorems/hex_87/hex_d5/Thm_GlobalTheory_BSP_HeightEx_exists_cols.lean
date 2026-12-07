-- Prove2me | Theorems.hex_87.hex_d5.Thm_GlobalTheory_BSP_HeightEx_exists_cols
-- name    : GlobalTheory.BSP.HeightEx.exists_cols
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:01:31.412825+00:00
-- url     : https://prove2.me/theorems/87d5d898-0ee4-52de-8f2a-ed53e4ecac12
-- title:
--   Height Ex: exists cols
-- statement:
--   The Height Ex construction uses the exists cols property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyDiscPeriodAinfBasisDataOfIsPer.lean#L80-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyDiscPeriodAinfBasisDataOfIsPer.lean#L80-L95

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_9d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsClosedDiscExtensionOfPowDvd
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Definitions.hex_6a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisActionExtendsToAinfDiscRings
import Definitions.hex_cd.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscToDiscInjectiveOfAdicBasisStatement
import Definitions.hex_33.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPeriodIsUnitWittTiltAndNeZeroStatement
import Definitions.hex_a0.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBoundedPeriodsDiscAinfStatement
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodsGaloisActionEqStatement
import Definitions.hex_c0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralElementsUnitFactorizationStatement
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralWittLatticeBasisStatement
import Definitions.hex_a4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeFrobeniusRationalColumnsStatement
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitSaturatedBasisEtaleLatticeStatement
import Definitions.hex_39.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimitStatement
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineDiscPeriodModuleIsClosedLAdicStatement
import Definitions.hex_90.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeRationalInColumnsStatement
import Definitions.hex_ed.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineLatticeDiscSpanFrobeniusStableStatement
import Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BasisDvdTauPowLPowAinfStatement
import Definitions.hex_af.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnitDiscBasisCrystallineLatticeStatement
import Definitions.hex_c3.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixMulEqEPowOfPeriodStatement
import Definitions.hex_e3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyDiscPeriodAinfBasisDataOfIsPer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightEx
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} (bk : BK K)

theorem GlobalTheory.BSP.HeightEx.exists_cols (hinj : Function.Injective bk.iA) {d : ℕ} {ι : Type}
    (v : ι → Matrix (Fin d) (Fin d) (Ainf l)) (β : ι → Ainf l) (c : Ainf l) (hc : c ≠ 0)
    (h : ∀ a b : Fin d, HasSum (fun i => bk.iA (v i a b * β i)) (bk.iA (c * if a = b then 1 else 0))) :
    ∃ σ : Fin d → ι × Fin d, (Matrix.of fun a b => v (σ b).1 a (σ b).2).det ≠ 0 := by sorry
