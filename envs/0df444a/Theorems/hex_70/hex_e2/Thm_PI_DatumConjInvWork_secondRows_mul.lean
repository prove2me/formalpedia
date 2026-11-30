-- Prove2me | Theorems.hex_70.hex_e2.Thm_PI_DatumConjInvWork_secondRows_mul
-- name    : PI.DatumConjInvWork.secondRows_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:26:46.999394+00:00
-- url     : https://prove2.me/theorems/70e274b3-8346-4dc6-8dd2-573c86700064
-- title:
--   Datum Conj Inv Work: second Rows mul
-- statement:
--   The Datum Conj Inv Work construction uses the second Rows mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ConjugationInvariance/SecondRowsBlockDiagMul.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ConjugationInvariance/SecondRowsBlockDiagMul.lean#L17-L20

import Mathlib
import Definitions.hex_9b.hex_a0.Def_Formalism_PeriodIntegrals_DatumConjInv
import Definitions.hex_6c.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugationInvariance_SecondRowsBlockDiagMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.DatumConjInvWork
variable {F : Type} [Field F] {a t : ℕ}

theorem PI.DatumConjInvWork.secondRows_mul (x : Matrix (Fin a ⊕ Fin t) (Fin a) F) (g : Matrix (Fin a) (Fin a) F) :
    toRows₂ (x * g) = toRows₂ x * g := by sorry
