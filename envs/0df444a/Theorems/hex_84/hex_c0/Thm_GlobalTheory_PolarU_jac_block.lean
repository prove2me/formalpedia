-- Prove2me | Theorems.hex_84.hex_c0.Thm_GlobalTheory_PolarU_jac_block
-- name    : GlobalTheory.PolarU.jac_block
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:17:08.424474+00:00
-- url     : https://prove2.me/theorems/84c068dc-6cce-5022-8612-a297b9e985a9
-- title:
--   Polar U: jac block
-- statement:
--   The Polar U construction uses the jac block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobianActionUpperRightBlockExpCoords.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacobianActionUpperRightBlockExpCoords.lean#L24-L29

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_f2.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasFDerivAtOfCompImmersion
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbsDetUnitaryMulMul
import Definitions.hex_53.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU

theorem GlobalTheory.PolarU.jac_block {p q : ℕ} (X Z : Fin p → Fin q → ℂ) (U : Matrix (Fin p) (Fin p) ℂ)
    (V : Matrix (Fin q) (Fin q) ℂ)
    (h : pY X = (Matrix.fromBlocks U 0 0 V : Mat p q)ᴴ * pY Z * Matrix.fromBlocks U 0 0 V) :
    Matrix.of X = Uᴴ * Matrix.of Z * V := by sorry
