-- Prove2me | Theorems.hex_90.hex_de.Thm_GlobalTheory_T_exists_weightPreservingPart_nonLowering_unit
-- name    : GlobalTheory.T.exists_weightPreservingPart_nonLowering_unit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T23:15:04.471036+00:00
-- url     : https://prove2.me/theorems/90dec048-bf0e-5581-893e-f4ba3e162091
-- title:
--   T: exists weight Preserving Part non Lowering unit
-- statement:
--   The T construction uses the exists weight Preserving Part non Lowering unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightPreservingPartNonLoweringUnitStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeightPreservingPartNonLoweringUnitStatement.lean#L8-L9

import Mathlib
import Definitions.hex_26.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnit
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_40.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeightPreservingPartNonLoweringUnitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory.Mem.UnipCocompact
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_weightPreservingPart_nonLowering_unit : ∀ {S ι : Type} [Ring S] [Fintype ι] (st : S →+ S) (ε : ι → S) (w : ι → ℤ) (τ : ι → ι), (∀ x y, st (x * y) = st y * st x) → (∀ x, st (st x) = x) → CompleteOrthogonalIdempotents ε → (∀ a, st (ε a) = ε (τ a)) → (∀ a, w (τ a) = -w a) → (∀ a, τ (τ a) = a) → ∀ x y : S, x * y = 1 → y * x = 1 → st x = y → (∀ a b, w a < w b → ε a * x * ε b = 0) → (∀ a b, w a < w b → ε a * y * ε b = 0) → ∃ m m' : S, m * m' = 1 ∧ m' * m = 1 ∧ st m = m' ∧ (∀ a b, w a ≠ w b → ε a * m * ε b = 0) ∧ (∀ a b, w a ≠ w b → ε a * m' * ε b = 0) ∧ x * m' - 1 ∈ raise ε w 0 ∧ ∀ S₀ : Subring S, (∀ a, ε a ∈ S₀) → x ∈ S₀ → y ∈ S₀ → m ∈ S₀ ∧ m' ∈ S₀ := by sorry
