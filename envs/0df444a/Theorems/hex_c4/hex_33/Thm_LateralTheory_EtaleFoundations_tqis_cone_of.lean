-- Prove2me | Theorems.hex_c4.hex_33.Thm_LateralTheory_EtaleFoundations_tqis_cone_of
-- name    : LateralTheory.EtaleFoundations.tqis.cone_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:03.763264+00:00
-- url     : https://prove2.me/theorems/c4337202-c11e-54f6-9cd2-d666d989365e
-- title:
--   tqis: cone of
-- statement:
--   The tqis construction uses the cone of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L255-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/conePf.lean#L255-L257

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_95.hex_1a.Def_Development_EtaleCohomology_TateTwists_conePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.tqis.cone_of : LateralTheory.EtaleFoundations.tqis.cone := by sorry
