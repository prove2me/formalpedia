-- Prove2me | Theorems.hex_b5.hex_66.Thm_GlobalTheory_Models_PolarBound_span_prop
-- name    : GlobalTheory.Models.PolarBound.span_prop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:47.663186+00:00
-- url     : https://prove2.me/theorems/b56608fe-2925-5489-9545-fdb148da84d7
-- title:
--   Polar Bound: span prop
-- statement:
--   The Polar Bound construction uses the span prop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCocyclesIndependentModCoboundariesLe.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CardCocyclesIndependentModCoboundariesLe.lean#L107-L115

import Mathlib
import Definitions.hex_d6.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistedModelAdmissibleCocycles
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_b2.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeSmulMem
import Definitions.hex_ad.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaMinusOneDivVariablePolarKernelLeSenWeightsStatement
import Definitions.hex_89.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRankStatement
import Definitions.hex_d6.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaNablaMemOfKillingPolynomialStatement
import Definitions.hex_ab.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleLetterDataWindowArithmeticStatement
import Definitions.hex_48.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardCocyclesIndependentModCoboundariesLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.PolarBound
variable {k : Type} [Field k] {l n m : ℕ} [Fact l.Prime] [CharP k l] [NeZero n] {R : RingPG k l}
omit [Fact l.Prime] [CharP k l] [NeZero n]

theorem GlobalTheory.Models.PolarBound.span_prop {s : ℕ} (c : Fin s → Vc k m) (g : Vc k m →ₗ[k] Vc k m) (P Q : Submodule k⟦X⟧ (Vc k m))
    (h : ∀ a, c a ∈ P ∧ g (c a) - c a ∈ Q) :
    ∀ x ∈ LinearMap.range (Fintype.linearCombination k c), x ∈ P ∧ g x - x ∈ Q := by sorry
