-- Prove2me | Theorems.hex_7c.hex_4c.Thm_LateralTheory_EtaleFoundations_etale_tensor_universal_property_of_degreewise
-- name    : LateralTheory.EtaleFoundations.etale_tensor_universal_property_of_degreewise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:34:49.258606+00:00
-- url     : https://prove2.me/theorems/7c4c369f-7c99-518a-9dab-574e4dc41214
-- title:
--   Etale Foundations: etale tensor universal property of degreewise
-- statement:
--   The Etale Foundations construction uses the etale tensor universal property of degreewise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorUniversalPropertyOfDegreewise.lean#L150-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorUniversalPropertyOfDegreewise.lean#L150-L157

import Definitions.hex_8b.hex_83.Def_Development_EtaleCohomology_TateTwists_EtaleTensorPairUniversalProperty
import Definitions.hex_17.hex_a9.Def_Development_EtaleCohomology_TateTwists_EtaleTensorUniversalPropertyOfDegreewise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem LateralTheory.EtaleFoundations.etale_tensor_universal_property_of_degreewise (hdeg : LateralTheory.EtaleFoundations.EtaleTensorDegreewiseMapExists) :
    LateralTheory.EtaleFoundations.EtaleTensorPairUniversalProperty := by sorry
