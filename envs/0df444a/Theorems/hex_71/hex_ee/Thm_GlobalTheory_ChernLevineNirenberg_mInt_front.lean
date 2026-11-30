-- Prove2me | Theorems.hex_71.hex_ee.Thm_GlobalTheory_ChernLevineNirenberg_mInt_front
-- name    : GlobalTheory.ChernLevineNirenberg.mInt_front
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:03:47.214453+00:00
-- url     : https://prove2.me/theorems/71ee0d8e-453c-4ec5-91ee-a2e264095954
-- title:
--   Chern Levine Nirenberg: m Int front
-- statement:
--   The Chern Levine Nirenberg construction uses the m Int front property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L119-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedIntegralBoundUnitPotentials.lean#L119-L125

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

theorem GlobalTheory.ChernLevineNirenberg.mInt_front {n : ℕ} (A : FinHolAtlas (n + 1) X) (Φ : Fin (n + 1) → LocPot X)
    (k : Fin (n + 1)) (g : X → ℝ) :
    mInt A Φ g = mInt A (Fin.cons (Φ k) (Fin.tail (Φ ∘ Equiv.swap 0 k))) g := by sorry
