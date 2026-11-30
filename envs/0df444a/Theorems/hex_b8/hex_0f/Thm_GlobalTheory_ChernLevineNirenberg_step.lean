-- Prove2me | Theorems.hex_b8.hex_0f.Thm_GlobalTheory_ChernLevineNirenberg_step
-- name    : GlobalTheory.ChernLevineNirenberg.step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:04:21.840199+00:00
-- url     : https://prove2.me/theorems/b80f2fb4-c46e-4a3c-bacd-27c36a8f33ce
-- title:
--   Chern Levine Nirenberg: step
-- statement:
--   The Chern Levine Nirenberg construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L68-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L68-L105

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]

theorem GlobalTheory.ChernLevineNirenberg.step {n : ℕ} [CompactSpace X] [T2Space X] (A : FinHolAtlas (n + 1) X) (Om : LocPot X)
    (τ : Fin n → LocPot X) (w v : X → ℝ) (hOm : IsPotential A Om) (hOmP : IsPsh A Om)
    (hτ : ∀ i, IsPotential A (τ i)) (hτP : ∀ i, IsPsh A (τ i)) (hw : A.Smooth w)
    (hwP : IsPsh A (Om + LocPot.ofFun w)) (hv : A.Smooth v) (hv1 : ∀ x, -1 ≤ v x)
    (hv0 : ∀ x, v x ≤ 0) :
    mInt A (Fin.cons (Om + LocPot.ofFun v) τ) (fun x => -w x) ≤
        mInt A (Fin.cons Om τ) (fun x => -w x) + mInt A (Fin.cons Om τ) (fun _ => 1) := by sorry
