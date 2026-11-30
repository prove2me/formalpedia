-- Prove2me | Theorems.hex_c1.hex_e4.Thm_LateralTheory_EtaleFoundations_ev_nat_pf
-- name    : LateralTheory.EtaleFoundations.ev_nat_pf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:30:30.129055+00:00
-- url     : https://prove2.me/theorems/c1e47f2a-39f2-5ac7-9745-57ecf5ab8d8d
-- title:
--   Etale Foundations: ev nat pf
-- statement:
--   The Etale Foundations construction uses the ev nat pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainEvaluationNaturalInRestriction.lean#L39-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCochainEvaluationNaturalInRestriction.lean#L39-L46

import Definitions.hex_a4.hex_b5.Def_Development_EtaleCohomology_TateTwists_UnitClassSpec
import Definitions.hex_e5.hex_0c.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationNaturalInRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.ev_nat_pf : EtaleCochainEvaluationNaturalInRestriction := by sorry
