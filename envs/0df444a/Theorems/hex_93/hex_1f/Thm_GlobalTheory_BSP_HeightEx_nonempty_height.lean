-- Prove2me | Theorems.hex_93.hex_1f.Thm_GlobalTheory_BSP_HeightEx_nonempty_height
-- name    : GlobalTheory.BSP.HeightEx.nonempty_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:58:59.623019+00:00
-- url     : https://prove2.me/theorems/931f85f1-b17f-5b7a-9dc3-181dc4b1f059
-- title:
--   Height Ex: nonempty height
-- statement:
--   The Height Ex construction uses the nonempty height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyDiscPeriodAinfBasisDataOfIsPer.lean#L123-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NonemptyDiscPeriodAinfBasisDataOfIsPer.lean#L123-L203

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

theorem GlobalTheory.BSP.HeightEx.nonempty_height : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) ℤ_[l]), (∀ g, IsUnit (ρ g)) → ∀ s : Seed bk d ρ τ, Nonempty (Height s) := by sorry
