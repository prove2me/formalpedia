-- Prove2me | Theorems.hex_6c.hex_55.Thm_LateralTheory_CohomologicalPurity_QisLocalPf_LeafQisLocal_of
-- name    : LateralTheory.CohomologicalPurity.QisLocalPf.LeafQisLocal_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:54:38.895067+00:00
-- url     : https://prove2.me/theorems/6c5524cb-cbfd-59e4-91be-b72ae4189be3
-- title:
--   Qis Local Pf: Leaf Qis Local of
-- statement:
--   The Qis Local Pf construction uses the Leaf Qis Local of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L57-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L57-L61

import Definitions.hex_0e.hex_bb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocCutAug
import Definitions.hex_8f.hex_9b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafQisLocalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.QisLocalPf
variable (R : Type) [CommRing R]

theorem LateralTheory.CohomologicalPurity.QisLocalPf.LeafQisLocal_of : TubeCut.LeafQisLocal := by sorry
