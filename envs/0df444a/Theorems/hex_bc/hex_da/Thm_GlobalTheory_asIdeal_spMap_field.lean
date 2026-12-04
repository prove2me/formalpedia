-- Prove2me | Theorems.hex_bc.hex_da.Thm_GlobalTheory_asIdeal_spMap_field
-- name    : GlobalTheory.asIdeal_spMap_field
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:40.840146+00:00
-- url     : https://prove2.me/theorems/bcdaf56f-e6c6-5cdc-8e60-ef4ee37d83c1
-- title:
--   Global Theory: as Ideal sp Map field
-- statement:
--   The Global Theory construction uses the as Ideal sp Map field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineRingHomPairOfSpecializes.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineRingHomPairOfSpecializes.lean#L10-L15

import Mathlib
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_d4.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateCondCongr
import Definitions.hex_37.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineRingHomPairOfSpecializes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel GlobalTheory.UPelLevel
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory

theorem GlobalTheory.asIdeal_spMap_field {B k : Type} [CommRing B] [Field k] (φ : B →+* k) (u : Sp k) :
    ((spMap φ).base u).asIdeal = RingHom.ker φ := by sorry
