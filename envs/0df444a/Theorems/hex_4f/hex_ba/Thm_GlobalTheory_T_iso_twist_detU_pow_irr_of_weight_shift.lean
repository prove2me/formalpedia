-- Prove2me | Theorems.hex_4f.hex_ba.Thm_GlobalTheory_T_iso_twist_detU_pow_irr_of_weight_shift
-- name    : GlobalTheory.T.iso_twist_detU_pow_irr_of_weight_shift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:31:45.420055+00:00
-- url     : https://prove2.me/theorems/4fba956d-d5bb-5880-a5cd-562b601d69aa
-- title:
--   T: iso twist det U pow irr of weight shift
-- statement:
--   The T construction uses the iso twist det U pow irr of weight shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoTwistDetIrrShiftStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoTwistDetIrrShiftStatement.lean#L7-L8

import Mathlib
import Definitions.hex_9c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShift
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_44.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShiftStatement
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist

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

theorem GlobalTheory.T.iso_twist_detU_pow_irr_of_weight_shift : ∀ (n : ℕ) (c : ℤ) (lam lam' : DomWeight n), (∀ i, lam'.w i = lam.w i + c) → Iso (twist (detU n ^ c) (irr n lam)) (irr n lam') := by sorry
