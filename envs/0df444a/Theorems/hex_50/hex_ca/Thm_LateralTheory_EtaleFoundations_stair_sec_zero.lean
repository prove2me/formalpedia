-- Prove2me | Theorems.hex_50.hex_ca.Thm_LateralTheory_EtaleFoundations_stair_sec_zero
-- name    : LateralTheory.EtaleFoundations.stair_sec_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:34:43.826643+00:00
-- url     : https://prove2.me/theorems/50ca8e3f-fc03-520c-8537-32ad8bce89ce
-- title:
--   Etale Foundations: stair sec zero
-- statement:
--   The Etale Foundations construction uses the stair sec zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCyclesLocallyLiftOfRowExactAndDescent.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleTensorCyclesLocallyLiftOfRowExactAndDescent.lean#L22-L25

import Definitions.hex_04.hex_cf.Def_Development_EtaleCohomology_TateTwists_EtaleTensorComplexLocallyExactOfLiftedSections
import Definitions.hex_85.hex_d2.Def_Development_EtaleCohomology_TateTwists_EtaleTensorCyclesLocallyLiftOfRowExactAndDescent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.stair_sec_zero {R : Type} [CommRing R] {F : Shv R} (hF : IsZero F) (U : Scheme.{0}) (y : Sec F U) : y = 0 := by sorry
