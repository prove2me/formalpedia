-- Prove2me | Theorems.hex_68.hex_77.Thm_GlobalTheory_FieldSize_exists_eq_top_of_root_step
-- name    : GlobalTheory.FieldSize.exists_eq_top_of_root_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:13:04.466001+00:00
-- url     : https://prove2.me/theorems/68779c5b-38b4-588d-bd3e-fa416ed618ba
-- title:
--   Field Size: exists eq top of root step
-- statement:
--   The Field Size construction uses the exists eq top of root step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCapitulationFieldSize.lean#L10-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsCapitulationFieldSize.lean#L10-L50

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_7c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinsetTypeNormPrincipal
import Definitions.hex_34.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_FieldSizeAdjoinKthRootStatement
import Definitions.hex_31.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCapitulationFieldSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.Mem
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize

theorem GlobalTheory.FieldSize.exists_eq_top_of_root_step {G ι : Type} [CommGroup G] [Finite G] [Preorder ι] (C : ι → Subgroup G)
    (hC : Monotone C) (S : ι → ℝ → Prop) (hS : ∀ i s t, s ≤ t → S i s → S i t)
    (step : ∀ i t (c : G) (k : ℕ), S i t → 0 < k → c ^ k ∈ C i → ∃ j, i ≤ j ∧ S j (t + Real.log k) ∧ c ∈ C j) :
    ∀ (m : ℕ) (i : ι) (t : ℝ), (C i).index = m → S i t → ∃ j, i ≤ j ∧ S j (t + Real.log m) ∧ C j = ⊤ := by sorry
