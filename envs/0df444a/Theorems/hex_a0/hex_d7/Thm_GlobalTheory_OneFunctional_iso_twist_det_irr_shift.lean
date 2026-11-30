-- Prove2me | Theorems.hex_a0.hex_d7.Thm_GlobalTheory_OneFunctional_iso_twist_det_irr_shift
-- name    : GlobalTheory.OneFunctional.iso_twist_det_irr_shift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:06:46.470409+00:00
-- url     : https://prove2.me/theorems/a0d7bdfe-0e17-5364-af69-773bfa886ca6
-- title:
--   One Functional: iso twist det irr shift
-- statement:
--   The One Functional construction uses the iso twist det irr shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoTwistDetIrrShift.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsoTwistDetIrrShift.lean#L39-L48

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_9c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsoTwistDetIrrShift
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
open GlobalTheory GlobalTheory.OneFunctional

theorem GlobalTheory.OneFunctional.iso_twist_det_irr_shift (n : ℕ) (c : ℤ) (lam lam' : DomWeight n) (h : ∀ i, lam'.w i = lam.w i + c) :
    Iso (twist (detU n ^ c) (irr n lam)) (irr n lam') := by sorry
