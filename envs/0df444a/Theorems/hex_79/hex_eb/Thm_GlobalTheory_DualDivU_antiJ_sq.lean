-- Prove2me | Theorems.hex_79.hex_eb.Thm_GlobalTheory_DualDivU_antiJ_sq
-- name    : GlobalTheory.DualDivU.antiJ_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:33:42.289039+00:00
-- url     : https://prove2.me/theorems/79eb69d3-4127-5722-80ef-9a7ad5c26cf6
-- title:
--   Dual Div U: anti J sq
-- statement:
--   The Dual Div U construction uses the anti J sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryDivisorDualLabel.lean#L48-L51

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

theorem GlobalTheory.DualDivU.antiJ_sq : antiJ L n * antiJ L n = 1 := by sorry
