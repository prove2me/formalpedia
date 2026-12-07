-- Prove2me | Theorems.hex_b9.hex_6c.Thm_GlobalTheory_T_fockCoinvariants_highestWeightCyclic_multiplicityOne
-- name    : GlobalTheory.T.fockCoinvariants_highestWeightCyclic_multiplicityOne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:49:37.681823+00:00
-- url     : https://prove2.me/theorems/b96ce314-3667-544b-a2f9-3bbbcd2e151e
-- title:
--   T: fock Coinvariants highest Weight Cyclic multiplicity One
-- statement:
--   The T construction uses the fock Coinvariants highest Weight Cyclic multiplicity One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantsHighestWeightCyclicMultiplicityOStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockCoinvariantsHighestWeightCyclicMultiplicityOStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOne
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoinvariantsHighestWeightCyclicMultiplicityOStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fockCoinvariants_highestWeightCyclic_multiplicityOne : ∀ (P Q R S : ℕ) (x : ℂ), CycMod (fockAct2 P Q R S) (coinv P Q R S x) := by sorry
