-- Prove2me | Theorems.hex_d3.hex_1b.Thm_GlobalTheory_ChernLevineNirenberg_bound_succ
-- name    : GlobalTheory.ChernLevineNirenberg.bound_succ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:04:08.728853+00:00
-- url     : https://prove2.me/theorems/d31b278f-e01e-4d8f-a1a9-45987847d3f9
-- title:
--   Chern Levine Nirenberg: bound succ
-- statement:
--   The Chern Levine Nirenberg construction uses the bound succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L148-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L148-L192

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

theorem GlobalTheory.ChernLevineNirenberg.bound_succ {n : ℕ} [CompactSpace X] [T2Space X] (A : FinHolAtlas (n + 1) X)
    (Om : LocPot X) (w : X → ℝ) (v : Fin (n + 1) → X → ℝ) (hOm : IsPotential A Om)
    (hOmP : IsPsh A Om) (hw : A.Smooth w) (hwP : IsPsh A (Om + LocPot.ofFun w))
    (hv : ∀ i, A.Smooth (v i) ∧ (∀ x, -1 ≤ v i x ∧ v i x ≤ 0) ∧
      IsPsh A (Om + LocPot.ofFun (v i))) (S : Finset (Fin (n + 1))) :
    mInt A (mixedFactors Om v S) (fun x => -w x) ≤
        mInt A (fun _ => Om) (fun x => -w x) + S.card * mInt A (fun _ => Om) (fun _ => 1) ∧
      mInt A (mixedFactors Om v S) (fun _ => 1) = mInt A (fun _ => Om) (fun _ => 1) := by sorry
