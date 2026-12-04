-- Prove2me | Theorems.hex_4d.hex_ae.Thm_GlobalTheory_RankOneReduction_pull_span
-- name    : GlobalTheory.RankOneReduction.pull_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:59:56.496988+00:00
-- url     : https://prove2.me/theorems/4dae802e-8ac5-5f95-a846-b1513079a830
-- title:
--   Rank One Reduction: pull span
-- statement:
--   The Rank One Reduction construction uses the pull span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankOneReductionFrobeniusPullbackEqShift.lean#L54-L65

import Mathlib
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_b6.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsPresOfRealD
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_31.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaActionReduction
import Definitions.hex_2c.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneReductionFrobeniusPullbackEqShift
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
variable {k : Type} [Field k]
variable {m : ℕ}

theorem GlobalTheory.RankOneReduction.pull_span {l : ℕ} (R : RingPG k l) (f : Vc k m →ₗ[k] Vc k m) (hf : Semi R.φ f) (x : Vc k m) :
    pull f (Submodule.span k⟦X⟧ {x}) = Submodule.span k⟦X⟧ {f x} := by sorry
