-- Prove2me | Theorems.hex_91.hex_d0.Thm_LateralTheory_EtaleFoundations_etale_cohomology_operation_comp_of_image_spec
-- name    : LateralTheory.EtaleFoundations.etale_cohomology_operation_comp_of_image_spec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:29:15.07538+00:00
-- url     : https://prove2.me/theorems/91d0adb7-d4e2-5e65-a6d0-75c7461eb796
-- title:
--   Etale Foundations: etale cohomology operation comp of image spec
-- statement:
--   The Etale Foundations construction uses the etale cohomology operation comp of image spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L56-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L56-L86

import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_db.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyOperationCompOfImageSpec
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
open OpCompPf

theorem LateralTheory.EtaleFoundations.etale_cohomology_operation_comp_of_image_spec (hspec : EtaleSemilinearCohomologyOperationImageSpec) : EtaleCochainSemilinearMapCompCompatible := by sorry
