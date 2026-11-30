-- Prove2me | Theorems.hex_53.hex_80.Thm_P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
-- name    : P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:13:08.36002+00:00
-- url     : https://prove2.me/theorems/5380f75e-1a52-501b-8dea-d9dbe967f01f
-- title:
--   P2 M Global Theory HWL Cmp  L apply f84d1be9e8fb: P2 M Global Theory HWL Cmp  L apply f84d1be9e8fb
-- statement:
--   The P2 M Global Theory HWL Cmp  L apply f84d1be9e8fb construction uses the P2 M Global Theory HWL Cmp  L apply f84d1be9e8fb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L131-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PeriodDiscExtensionTateElement.lean#L131-L134

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_3a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodDiscExtensionTateElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Cmp
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : WGam PD LL O v n s}
open TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : _root_.Formalism.WeaklyAdmissibleFiltrations.PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n s : ℕ}
    {Γ : _root_.GlobalTheory.HWL.WGam PD LL O v n s}

theorem P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb (R : _root_.GlobalTheory.HWL.WSer Γ) (g : Γ.Gam) (a : _root_.Formalism.BasicNotions.LetA LL n) : _root_.GlobalTheory.HWL.Cmp.γL R g a =
    fun k => PowerSeries.subst (PowerSeries.map (algebraMap O LL) (R.γ₀ g PowerSeries.X)) (a k) := by sorry

alias «GlobalTheory».«HWL».«Cmp».«γL_apply» := P2M_GlobalTheory_HWL_Cmp__L_apply_f84d1be9e8fb
