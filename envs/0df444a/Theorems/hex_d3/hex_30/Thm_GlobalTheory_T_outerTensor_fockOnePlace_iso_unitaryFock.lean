-- Prove2me | Theorems.hex_d3.hex_30.Thm_GlobalTheory_T_outerTensor_fockOnePlace_iso_unitaryFock
-- name    : GlobalTheory.T.outerTensor_fockOnePlace_iso_unitaryFock
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:46:07.078206+00:00
-- url     : https://prove2.me/theorems/d33014ec-cb8e-59ca-814b-8a53bfc74592
-- title:
--   T: outer Tensor fock One Place iso unitary Fock
-- statement:
--   The T construction uses the outer Tensor fock One Place iso unitary Fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFockStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OuterTensorFockOnePlaceIsoUnitaryFockStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFock
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_d3.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OuterTensorFockOnePlaceIsoUnitaryFockStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.outerTensor_fockOnePlace_iso_unitaryFock : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a b : ℕ) (α β : ι → ℤ), Iso (outer₂ fun τ => fockOne a b (α τ) (β τ)) (fock a b α β) := by sorry
