-- Prove2me | Theorems.hex_bf.hex_f0.Thm_LateralTheory_EtaleFoundations_tqis_acyc_of
-- name    : LateralTheory.EtaleFoundations.tqis.acyc_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:57:02.719713+00:00
-- url     : https://prove2.me/theorems/bff08fb4-82a2-4995-95e4-592246490be8
-- title:
--   tqis: acyc of
-- statement:
--   The tqis construction uses the acyc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycPf.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/acycPf.lean#L30-L32

import Definitions.hex_20.hex_e3.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPreservesQuasiIsoOfAcyclicAndCone
import Definitions.hex_20.hex_55.Def_Development_EtaleCohomology_TateTwists_acycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open scoped TensorProduct
open LateralTheory.EtaleFoundations.acyc

theorem LateralTheory.EtaleFoundations.tqis.acyc_of (hI : acycIff) (hC : column) (hS : stair) : LateralTheory.EtaleFoundations.tqis.acyc := by sorry
