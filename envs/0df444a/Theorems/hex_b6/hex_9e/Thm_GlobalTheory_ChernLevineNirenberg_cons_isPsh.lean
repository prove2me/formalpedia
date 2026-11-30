-- Prove2me | Theorems.hex_b6.hex_9e.Thm_GlobalTheory_ChernLevineNirenberg_cons_isPsh
-- name    : GlobalTheory.ChernLevineNirenberg.cons_isPsh
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:03:53.39196+00:00
-- url     : https://prove2.me/theorems/b69e05fd-0fe5-4e7f-9453-00318aec63e9
-- title:
--   Chern Levine Nirenberg: cons is Psh
-- statement:
--   The Chern Levine Nirenberg construction uses the cons is Psh property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L60-L66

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

theorem GlobalTheory.ChernLevineNirenberg.cons_isPsh {n : ℕ} (A : FinHolAtlas (n + 1) X) (P : LocPot X)
    (τ : Fin n → LocPot X) (hP : IsPsh A P) (hτ : ∀ i, IsPsh A (τ i)) :
    ∀ i, IsPsh A ((Fin.cons P τ : Fin (n + 1) → LocPot X) i) := by sorry
