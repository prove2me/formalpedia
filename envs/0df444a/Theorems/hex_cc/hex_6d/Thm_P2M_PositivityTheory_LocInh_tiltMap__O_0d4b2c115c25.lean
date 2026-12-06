-- Prove2me | Theorems.hex_cc.hex_6d.Thm_P2M_PositivityTheory_LocInh_tiltMap__O_0d4b2c115c25
-- name    : P2M_PositivityTheory_LocInh_tiltMap__O_0d4b2c115c25
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:58:34.710675+00:00
-- url     : https://prove2.me/theorems/cc6df0f6-51aa-5863-862b-71bfe7abf9de
-- title:
--   P2 M Positivity Theory Loc Inh tilt Map  O 0d4b2c115c25: P2 M Positivity Theory Loc Inh tilt Map  O 0d4b2c115c25
-- statement:
--   The P2 M Positivity Theory Loc Inh tilt Map  O 0d4b2c115c25 construction uses the P2 M Positivity Theory Loc Inh tilt Map  O 0d4b2c115c25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L109-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/AinfMapSurjective.lean#L109-L109

import Mathlib
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem P2M_PositivityTheory_LocInh_tiltMap__O_0d4b2c115c25 : Per6.tiltMap l (εO l) = epsilon l := by sorry

alias «PositivityTheory».«LocInh».«tiltMap_εO» := P2M_PositivityTheory_LocInh_tiltMap__O_0d4b2c115c25
