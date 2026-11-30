-- Prove2me | Theorems.hex_d6.hex_59.Thm_GlobalTheory_T_adelicLatticeStabiliser_isCompact_isOpen
-- name    : GlobalTheory.T.adelicLatticeStabiliser_isCompact_isOpen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:14:24.246059+00:00
-- url     : https://prove2.me/theorems/d659e521-be34-5a8c-a4ec-9b7200a8d9ee
-- title:
--   T: adelic Lattice Stabiliser is Compact is Open
-- statement:
--   The T construction uses the adelic Lattice Stabiliser is Compact is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeStabiliserIsCompactIsOpenStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicLatticeStabiliserIsCompactIsOpenStatement.lean#L7-L8

import Mathlib
import Definitions.hex_06.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpen
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_49.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeStabiliserIsCompactIsOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicLatticeStabiliser_isCompact_isOpen : ∀ (I : AutInst), IsCompact I.Kset ∧ IsOpen I.Kset ∧ LocallyCompactSpace I.Gf ∧ T2Space I.Gf := by sorry
