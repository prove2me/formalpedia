-- Prove2me | Theorems.hex_80.hex_9c.Thm_LateralTheory_CohomologicalPurity_NbPf_nb
-- name    : LateralTheory.CohomologicalPurity.NbPf.nb
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:35:45.12723+00:00
-- url     : https://prove2.me/theorems/809c5247-426a-505b-ae02-b18cefc64e84
-- title:
--   Nb Pf: nb
-- statement:
--   The Nb Pf construction uses the nb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafNbPf.lean#L48-L63

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_c2.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.NbPf
variable {A B : Type} [CommRing A] [CommRing B]

theorem LateralTheory.CohomologicalPurity.NbPf.nb (hE : LeafExc) : Cl.LeafNb := by sorry
