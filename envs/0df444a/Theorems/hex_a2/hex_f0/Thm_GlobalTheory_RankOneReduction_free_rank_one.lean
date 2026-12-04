-- Prove2me | Theorems.hex_a2.hex_f0.Thm_GlobalTheory_RankOneReduction_free_rank_one
-- name    : GlobalTheory.RankOneReduction.free_rank_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:26.232575+00:00
-- url     : https://prove2.me/theorems/a2f08680-53ca-5c61-be83-abef54c4dd6b
-- title:
--   Rank One Reduction: free rank one
-- statement:
--   The Rank One Reduction construction uses the free rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L78-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L78-L115

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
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
open GlobalTheory GlobalTheory.RankOneReduction
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries

theorem GlobalTheory.RankOneReduction.free_rank_one {O k M : Type} [CommRing O] [Field k] [Algebra O k] [AddCommGroup M] [Module O M]
    [Module.Free O M] {lam : O} (hs : Function.Surjective (algebraMap O k))
    (hk : ∀ x, algebraMap O k x = 0 ↔ lam ∣ x) {m : ℕ} (hm : m = 1) (q : M →ₗ[O] (Fin m → k))
    (hq : Function.Surjective q) (hker : KerIs lam q) :
    Module.finrank O M = 1 ∧ ∃ e : M, e ≠ 0 ∧ ∀ x, ∃ c : O, x = c • e := by sorry
