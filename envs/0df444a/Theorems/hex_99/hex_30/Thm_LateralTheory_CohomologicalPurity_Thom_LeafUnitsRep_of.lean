-- Prove2me | Theorems.hex_99.hex_30.Thm_LateralTheory_CohomologicalPurity_Thom_LeafUnitsRep_of
-- name    : LateralTheory.CohomologicalPurity.Thom.LeafUnitsRep_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:43.223414+00:00
-- url     : https://prove2.me/theorems/9930f12d-2419-5a90-a6c9-43ad6f5519e4
-- title:
--   Thom: Leaf Units Rep of
-- statement:
--   The Thom construction uses the Leaf Units Rep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafUnitsRepPf.lean#L121-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafUnitsRepPf.lean#L121-L124

import Definitions.hex_4c.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailNervePf
import Definitions.hex_af.hex_58.Def_Development_EtaleCohomology_CohomologicalPurity_LeafUnitsRepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open UnitsRepPf

theorem LateralTheory.CohomologicalPurity.Thom.LeafUnitsRep_of : LeafUnitsRep := by sorry
