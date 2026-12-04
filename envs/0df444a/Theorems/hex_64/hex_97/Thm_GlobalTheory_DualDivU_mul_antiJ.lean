-- Prove2me | Theorems.hex_64.hex_97.Thm_GlobalTheory_DualDivU_mul_antiJ
-- name    : GlobalTheory.DualDivU.mul_antiJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:09:38.925315+00:00
-- url     : https://prove2.me/theorems/6497da03-1806-5d32-96bf-aed47b41ce85
-- title:
--   Dual Div U: mul anti J
-- statement:
--   The Dual Div U construction uses the mul anti J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L43-L46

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

theorem GlobalTheory.DualDivU.mul_antiJ (A : Matrix (Fin n) (Fin n) L) (i j : Fin n) : (A * antiJ L n) i j = A i j.rev := by sorry
