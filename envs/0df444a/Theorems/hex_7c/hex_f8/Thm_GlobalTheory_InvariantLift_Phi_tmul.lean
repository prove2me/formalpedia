-- Prove2me | Theorems.hex_7c.hex_f8.Thm_GlobalTheory_InvariantLift_Phi_tmul
-- name    : GlobalTheory.InvariantLift.Phi_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:59:36.776009+00:00
-- url     : https://prove2.me/theorems/7cf86393-1cff-555d-b005-400f7da74e63
-- title:
--   Invariant Lift: Phi tmul
-- statement:
--   The Invariant Lift construction uses the Phi tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L70-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/XiQuotientInvariantsLiftRationally.lean#L70-L73

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinf
import Definitions.hex_0a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodData
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_aa.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_XiQuotientInvariantsLiftRationally
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.InvariantLift
open TensorProduct Module
variable {R F T V B M : Type} [CommRing R] [Field F] [Algebra R F] [AddCommGroup T] [Module R T]
  [AddCommGroup V] [Module F V] [AddCommGroup B] [Module F B] [AddCommGroup M] [Module R M]

theorem GlobalTheory.InvariantLift.Phi_tmul (i : T →+ V) (hi : ∀ (c : R) t, i (c • t) = algebraMap R F c • i t) (β : M →+ B)
    (hβ : ∀ (c : R) m, β (c • m) = algebraMap R F c • β m) (t : T) (m : M) :
    Phi i hi β hβ (t ⊗ₜ[R] m) = i t ⊗ₜ[F] β m := by sorry
