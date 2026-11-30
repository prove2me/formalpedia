-- Prove2me | Theorems.hex_95.hex_d8.Thm_LateralTheory_CohomologicalPurity_TubeCut_etaleOpenCovSieve
-- name    : LateralTheory.CohomologicalPurity.TubeCut.etaleOpenCovSieve
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:54:09.575098+00:00
-- url     : https://prove2.me/theorems/95d8c504-11ed-5ed6-870a-0e178e41d65d
-- title:
--   Tube Cut: etale Open Cov Sieve
-- statement:
--   The Tube Cut construction uses the etale Open Cov Sieve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugInjPf.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafAugInjPf.lean#L40-L48

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.etaleOpenCovSieve : EtaleOpenCovSieve := by sorry
