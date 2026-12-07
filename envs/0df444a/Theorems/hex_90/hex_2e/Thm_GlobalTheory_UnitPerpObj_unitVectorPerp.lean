-- Prove2me | Theorems.hex_90.hex_2e.Thm_GlobalTheory_UnitPerpObj_unitVectorPerp
-- name    : GlobalTheory.UnitPerpObj.unitVectorPerp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:29:37.648788+00:00
-- url     : https://prove2.me/theorems/902e8dda-72e0-5612-b6d4-32d6fdbddc4f
-- title:
--   Unit Perp Obj: unit Vector Perp
-- statement:
--   The Unit Perp Obj construction uses the unit Vector Perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerp.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/UnitVectorPerp.lean#L8-L9

import Mathlib
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Definitions.hex_0a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerpAllIff
import Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
import Definitions.hex_42.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitVectorPerp
import Theorems.hex_2f.hex_0a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeComplements_UnitVectorPerpAll_unitVectorPerp
import Theorems.hex_0c.hex_b2.Thm_GlobalTheory_UnitPerp_unitVectorPerp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnitPerpObj

theorem GlobalTheory.UnitPerpObj.unitVectorPerp (D : Formalism.BasicNotions.D7) : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.UnitVectorPerp D := by sorry
