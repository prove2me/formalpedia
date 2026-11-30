-- Prove2me | Theorems.hex_88.hex_1f.Thm_GlobalTheory_TopSteps_CharAllCoef_isLocallyConstant_twCoef
-- name    : GlobalTheory.TopSteps.CharAllCoef.isLocallyConstant_twCoef
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:04:32.870756+00:00
-- url     : https://prove2.me/theorems/881fccfe-f042-5941-a18e-1a08bb6f3124
-- title:
--   Char All Coef: is Locally Constant tw Coef
-- statement:
--   The Char All Coef construction uses the is Locally Constant tw Coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocallyConstantTwCoef.lean#L164-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsLocallyConstantTwCoef.lean#L164-L177

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocallyConstantTwCoef
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
open ReciprocityTheory.Def (Z1 H1)
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CharAllCoef

theorem GlobalTheory.TopSteps.CharAllCoef.isLocallyConstant_twCoef {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G]
    {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL] [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    [Algebra ℤ_[l] O] (Γ : GalData G Qp LL O) (χ : G → ℤ_[l]ˣ) (hc : Continuous χ)
    (hε : ∀ g, (Γ.ε g : O) = algebraMap ℤ_[l] O (χ g)) (c : ℕ)
    (Y : Type) [AddCommGroup Y] [Module O Y] [Finite Y] (m : O ⊗[O] Y) :
    IsLocallyConstant fun g => twCoef (Γ.Wchi c) Γ.χ₁ Y g m := by sorry
