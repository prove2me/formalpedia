-- Prove2me | Theorems.hex_be.hex_ff.Thm_GlobalTheory_RealLift_SpLie_Jm_eq_diagonal
-- name    : GlobalTheory.RealLift.SpLie.Jm_eq_diagonal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:01:39.221489+00:00
-- url     : https://prove2.me/theorems/beff09f2-754d-582c-8f09-2345dcaff043
-- title:
--   Sp Lie: Jm eq diagonal
-- statement:
--   The Sp Lie construction uses the Jm eq diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc.lean#L14-L17

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_b8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open MeasureTheory Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.RealWeil
open GlobalTheory GlobalTheory.RealLift GlobalTheory.RealLift.SpLie
open Matrix

theorem GlobalTheory.RealLift.SpLie.Jm_eq_diagonal (p q : ℕ) : Jm p q = Matrix.diagonal sgnD := by sorry
