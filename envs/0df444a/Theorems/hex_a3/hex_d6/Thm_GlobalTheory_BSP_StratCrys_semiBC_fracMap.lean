-- Prove2me | Theorems.hex_a3.hex_d6.Thm_GlobalTheory_BSP_StratCrys_semiBC_fracMap
-- name    : GlobalTheory.BSP.StratCrys.semiBC_fracMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:18:22.366629+00:00
-- url     : https://prove2.me/theorems/a3d611e5-46b7-5ce3-b1d2-effc8a8d2644
-- title:
--   Strat Crys: semi BC frac Map
-- statement:
--   The Strat Crys construction uses the semi BC frac Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFramedFCrystalOfStratifiedPhiModule.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFramedFCrystalOfStratifiedPhiModule.lean#L63-L69

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_0b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeIffIsBaseChangeStatement
import Definitions.hex_e2.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrismCoverReceivingBreuilKisinStatement
import Definitions.hex_bb.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveAndRangeOfPrismCoverStatement
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedPhiModuleValueStatement
import Definitions.hex_b0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsStratifiedValueTransitionBaseChangeStatement
import Definitions.hex_cf.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalizedFractionSemilinearTransitionStatement
import Definitions.hex_ef.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeLocalizedOfTorsionBoundedStatement
import Definitions.hex_44.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinHomEisensteinSpanAndNonZeroDivisorStatement
import Definitions.hex_ae.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusOnStratifiedValueStatement
import Definitions.hex_51.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StratifiedValueFrobeniusCommTransitionStatement
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LinearizedFrobeniusInvertibleUpToPowStatement
import Definitions.hex_a9.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFramedFCrystalOfStratifiedPhiModule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StratCrys
variable {l : ℕ} [Fact l.Prime] {K : FinExt l} {bk : BK K} {d : ℕ} {S : Strat bk d}

theorem GlobalTheory.BSP.StratCrys.semiBC_fracMap {B : Obj l ↥(OL K)} {N : Type} [AddCommGroup N] [Module B.A N] (V : Eval S B N)
    (t : B.A) (ht : t ∈ B.I) (Ψ : N →ₛₗ[B.D.φ] N) (hΨ : IsPsi V t Ψ) : SemiBC (fracMap t S.a Ψ) := by sorry
