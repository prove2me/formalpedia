-- Prove2me | Theorems.hex_72.hex_9d.Thm_GlobalTheory_BSP_EtReal_equivFun_map
-- name    : GlobalTheory.BSP.EtReal.equivFun_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:44:43.19889+00:00
-- url     : https://prove2.me/theorems/729dd739-db0f-5cd5-a466-7b07f24c22c7
-- title:
--   Et Real: equiv Fun map
-- statement:
--   The Et Real construction uses the equiv Fun map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleRealisationOfFramedMatrices.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EtaleRealisationOfFramedMatrices.lean#L32-L47

import Mathlib
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdIPowLe
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_30.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeExistsBasisEqImageOfBasisStatement
import Definitions.hex_5a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSemilinearBaseChangeOfBasisMapsToBasisStatement
import Definitions.hex_c9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalFrobeniusPullbackBasisStatement
import Definitions.hex_5a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaleRealisationOfFramedMatrices
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.EtReal
open Matrix
variable {l : ℕ} [hl : Fact l.Prime]

theorem GlobalTheory.BSP.EtReal.equivFun_map {T : Type} [AddCommGroup T] [Module ℤ_[l] T] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℤ_[l] T) (s : WCb l ≃ₐ[ℤ_[l]] WCb l) (r : T →ₗ[ℤ_[l]] T) (y : WCb l ⊗[ℤ_[l]] T) :
    (b.baseChange (WCb l)).equivFun (TensorProduct.map s.toLinearMap r y) =
      (LinearMap.toMatrix b b r).map (algebraMap ℤ_[l] (WCb l)) *ᵥ
        fun k => s ((b.baseChange (WCb l)).equivFun y k) := by sorry
