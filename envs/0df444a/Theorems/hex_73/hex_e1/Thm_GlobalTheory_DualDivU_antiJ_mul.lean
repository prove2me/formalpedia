-- Prove2me | Theorems.hex_73.hex_e1.Thm_GlobalTheory_DualDivU_antiJ_mul
-- name    : GlobalTheory.DualDivU.antiJ_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:37:00.86066+00:00
-- url     : https://prove2.me/theorems/73e1826a-28f3-53bb-a619-c0ebaefce871
-- title:
--   Dual Div U: anti J mul
-- statement:
--   The Dual Div U construction uses the anti J mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L40-L41

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.DualDivU
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.DualDivU.antiJ_mul (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) : (antiJ L n * A) i j = A i.rev j := by sorry
