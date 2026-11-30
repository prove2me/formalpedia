-- Prove2me | Theorems.hex_96.hex_c2.Thm_LateralTheory_CohomologicalPurity_QisLocalPf_chainsN_eq
-- name    : LateralTheory.CohomologicalPurity.QisLocalPf.chainsN_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:09.668207+00:00
-- url     : https://prove2.me/theorems/96c2c791-910c-50a0-9639-e9b4a987d18f
-- title:
--   Qis Local Pf: chains N eq
-- statement:
--   The Qis Local Pf construction uses the chains N eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafQisLocalPf.lean#L20-L23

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

theorem LateralTheory.CohomologicalPurity.QisLocalPf.chainsN_eq : chainsN R = TubeCut.chainsP R ⋙ (Fsh R).mapHomologicalComplex _ := by sorry
