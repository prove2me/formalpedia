-- Prove2me | Theorems.hex_70.hex_60.Thm_LateralTheory_CohomologicalPurity_Thom_tauLin
-- name    : LateralTheory.CohomologicalPurity.Thom.tauLin
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:35.577376+00:00
-- url     : https://prove2.me/theorems/7060abad-7205-5e15-bffa-4a410681dd93
-- title:
--   Thom: tau Lin
-- statement:
--   The Thom construction uses the tau Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauPf.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauPf.lean#L44-L49

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_c7.hex_d5.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTauPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom

theorem LateralTheory.CohomologicalPurity.Thom.tauLin : LeafTauLin := by sorry
