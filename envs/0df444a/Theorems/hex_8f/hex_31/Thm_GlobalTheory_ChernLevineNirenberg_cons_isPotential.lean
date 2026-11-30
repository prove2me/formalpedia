-- Prove2me | Theorems.hex_8f.hex_31.Thm_GlobalTheory_ChernLevineNirenberg_cons_isPotential
-- name    : GlobalTheory.ChernLevineNirenberg.cons_isPotential
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:40.976415+00:00
-- url     : https://prove2.me/theorems/8f31da84-e626-457b-a1dc-7978c7898078
-- title:
--   Chern Levine Nirenberg: cons is Potential
-- statement:
--   The Chern Levine Nirenberg construction uses the cons is Potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L52-L58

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

theorem GlobalTheory.ChernLevineNirenberg.cons_isPotential {n : ℕ} (A : FinHolAtlas (n + 1) X) (P : LocPot X)
    (τ : Fin n → LocPot X) (hP : IsPotential A P) (hτ : ∀ i, IsPotential A (τ i)) :
    ∀ i, IsPotential A ((Fin.cons P τ : Fin (n + 1) → LocPot X) i) := by sorry
