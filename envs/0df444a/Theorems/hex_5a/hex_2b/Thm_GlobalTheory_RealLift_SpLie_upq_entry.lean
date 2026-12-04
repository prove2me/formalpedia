-- Prove2me | Theorems.hex_5a.hex_2b.Thm_GlobalTheory_RealLift_SpLie_upq_entry
-- name    : GlobalTheory.RealLift.SpLie.upq_entry
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:10:02.164997+00:00
-- url     : https://prove2.me/theorems/5a2bcdd1-77fc-529e-a6f0-ad42e5c3ea88
-- title:
--   Sp Lie: upq entry
-- statement:
--   The Sp Lie construction uses the upq entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymplecticLieOfIndefiniteUnitaryLieRightAc.lean#L22-L27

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

theorem GlobalTheory.RealLift.SpLie.upq_entry {r s : ℕ} {Y : Mat r s} (hY : Y ∈ upq r s) (b k : Ix r s) :
    star (Y k b) * sgnD k + sgnD b * Y b k = 0 := by sorry
