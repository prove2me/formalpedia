-- Prove2me | Theorems.hex_c9.hex_44.Thm_GlobalTheory_T_coeff_powerSeriesEvalTwoGroups_single_pair
-- name    : GlobalTheory.T.coeff_powerSeriesEvalTwoGroups_single_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:45:24.246763+00:00
-- url     : https://prove2.me/theorems/c944f427-f93c-5e48-8b72-acf3ec699904
-- title:
--   T: coeff power Series Eval Two Groups single pair
-- statement:
--   The T construction uses the coeff power Series Eval Two Groups single pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsSinglePairStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffPowerSeriesEvalTwoGroupsSinglePairStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSinglePair
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_30.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffPowerSeriesEvalTwoGroupsSinglePairStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_powerSeriesEvalTwoGroups_single_pair : ∀ (R : Type) [CommRing R] (d : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) R) (m : Fin d) (γ : Fin d ⊕ Fin d →₀ ℕ), coeff γ (at2 c (Pi.single m (X (Sum.inl m) : MvPowerSeries (Fin d ⊕ Fin d) R)) (Pi.single m (X (Sum.inr m)))) = if γ = Finsupp.single (Sum.inl m) (γ (Sum.inl m)) + Finsupp.single (Sum.inr m) (γ (Sum.inr m)) then coeff γ c else 0 := by sorry
