-- Prove2me | Theorems.hex_b4.hex_16.Thm_GlobalTheory_UnitaryIdemCut_cutGL_conj
-- name    : GlobalTheory.UnitaryIdemCut.cutGL_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:16:44.832833+00:00
-- url     : https://prove2.me/theorems/b4160070-3080-50a6-a6e2-d2879450ab13
-- title:
--   Unitary Idem Cut: cut GL conj
-- statement:
--   The Unitary Idem Cut construction uses the cut GL conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentTwistedGroupEndomorphism.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IdempotentTwistedGroupEndomorphism.lean#L42-L45

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_ec.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitaryIdemCut
open Matrix Formalism.UG
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.UnitaryIdemCut.cutGL_conj (b : A) (hb : b * b = b) (β g : GL n A) :
    cutGL b hb (β * g * β⁻¹) = β * cutGL b hb g * β⁻¹ := by sorry
