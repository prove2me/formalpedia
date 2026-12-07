-- Prove2me | Theorems.hex_aa.hex_f9.Thm_GlobalTheory_BSP_envPoint_factors
-- name    : GlobalTheory.BSP.envPoint_factors
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:21.417481+00:00
-- url     : https://prove2.me/theorems/aaf95f68-dad1-5b3b-9470-3af05e92c103
-- title:
--   BSP: env Point factors
-- statement:
--   The BSP construction uses the env Point factors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopePointFactorsThroughSection.lean#L98-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinEnvelopePointFactorsThroughSection.lean#L98-L156

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusCompatibleLiftStatement
import Definitions.hex_86.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductHomEqOfAgreeStatement
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfEnvelopeModPrimePropertiesStatement
import Definitions.hex_eb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisConjOfTeichmullerCongrStatement
import Definitions.hex_6d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorEqTeichmullerOfFrobeniusEqPowSelfStatement
import Definitions.hex_03.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEisensteinImageTeichmullerPowStatement
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorTeichmullerIsAdicCompleteOfPerfectStatement
import Definitions.hex_da.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WittVectorRingHomEqMapOfCoeffZeroStatement
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_ae.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEnvelopePointFactorsThroughSection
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
open GlobalTheory GlobalTheory.BSP

theorem GlobalTheory.BSP.envPoint_factors : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K)
    (En : Env bk (ainfObj K) (bk.ev bk.E) (bk.ev X)) (O : Type) [CommRing O] [IsDomain O] [ValuationRing O]
    [CharP O l] [PerfectRing O l] (f : En.Q.A →+* O), f (En.inl.f (bk.ev X)) ≠ 0 →
    ¬ IsUnit (f (En.inl.f (bk.ev X))) → IsAdicComplete (Ideal.span {f (En.inl.f (bk.ev X))}) O →
    ∃ (g : ↥(GK K)) (s : Hom En.Q (ainfObj K)) (ψ : OCb l →+* O), s.comp En.inl = Hom.id _ ∧
      s.comp En.inr = (ainfHom K g).comp bk.ι ∧
      ∀ a, f a = ψ (WittVector.coeff (p := l) (R := OCb l) (s.f a) 0) := by sorry
