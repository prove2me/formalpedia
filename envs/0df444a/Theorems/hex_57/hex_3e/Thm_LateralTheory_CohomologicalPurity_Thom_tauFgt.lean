-- Prove2me | Theorems.hex_57.hex_3e.Thm_LateralTheory_CohomologicalPurity_Thom_tauFgt
-- name    : LateralTheory.CohomologicalPurity.Thom.tauFgt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:36:40.845148+00:00
-- url     : https://prove2.me/theorems/573eb509-594c-568a-9f96-560cbe37efe0
-- title:
--   Thom: tau Fgt
-- statement:
--   The Thom construction uses the tau Fgt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauPf.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafTauPf.lean#L51-L56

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

theorem LateralTheory.CohomologicalPurity.Thom.tauFgt : LeafTauFgt := by sorry
