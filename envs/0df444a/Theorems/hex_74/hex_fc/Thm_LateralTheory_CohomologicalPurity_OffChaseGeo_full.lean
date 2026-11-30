-- Prove2me | Theorems.hex_74.hex_fc.Thm_LateralTheory_CohomologicalPurity_OffChaseGeo_full
-- name    : LateralTheory.CohomologicalPurity.OffChaseGeo_full
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:56.354931+00:00
-- url     : https://prove2.me/theorems/74fc76c6-6e02-59e1-b395-241527110304
-- title:
--   Cohomological Purity: Off Chase Geo full
-- statement:
--   The Cohomological Purity construction uses the Off Chase Geo full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L132-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/ResLECompIsoOpenInfPreimageHomNaturality.lean#L132-L132

import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Definitions.hex_46.hex_94.Def_Development_EtaleCohomology_CohomologicalPurity_ResLECompIsoOpenInfPreimageHomNaturality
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.OffChaseGeo_full : OffChaseGeo := by sorry
