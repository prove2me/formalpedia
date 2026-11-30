-- Prove2me | Theorems.hex_8e.hex_38.Thm_GroundTheory_Global_map_scaleCoeffs
-- name    : GroundTheory.Global.map_scaleCoeffs
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:40.511927+00:00
-- url     : https://prove2.me/theorems/8e38870d-5ab4-55b5-9565-dd91d41dd3c3
-- title:
--   Global: map scale Coeffs
-- statement:
--   The Global construction uses the map scale Coeffs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/TorsionReduction.lean#L20-L22

import Mathlib
import Definitions.hex_f7.hex_1b.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionNonsingularPoints
import Definitions.hex_a4.hex_66.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_SingularCubic
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_d8.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_TorsionReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian
variable {R : Type*} [CommRing R]

theorem GroundTheory.Global.map_scaleCoeffs {S : Type*} [CommRing S] (f : R →+* S) (W : WeierstrassCurve R) (a : R) :
    (scaleCoeffs W a).map f = scaleCoeffs (W.map f) (f a) := by sorry
