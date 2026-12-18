-- Prove2me | Theorems.hex_67.hex_5a.Thm_GlobalTheory_UPel_HT_Hecke_isSeparated_model_str
-- name    : GlobalTheory.UPel.HT.Hecke.isSeparated_model_str
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T07:21:51.265+00:00
-- url     : https://prove2.me/theorems/675a7b14-9f45-5ffa-96d8-284b0219ffce
-- title:
--   Hecke: is Separated model str
-- statement:
--   The Hecke construction uses the is Separated model str property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjective.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHeckeMapFiniteEtaleSurjective.lean#L16-L23

import Mathlib
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorIntegralModelNonemptyStatement
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdjointPrimeToPSimilitudeStatement
import Definitions.hex_4c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapHarrisTaylorIntegralModelsStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorLevelForgettingFiniteEtaleSurjectiveStatement
import Definitions.hex_0f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorHeckeMapCompEqForgetLevelStatement
import Definitions.hex_be.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleOfCompEtaleSameRelativeDimensionStatement
import Definitions.hex_a0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleIsFiniteOfCompEtaleSurjectiveStatement
import Definitions.hex_6c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeMapFiniteEtaleSurjective
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke

theorem GlobalTheory.UPel.HT.Hecke.isSeparated_model_str {p : ℕ} [Fact p.Prime] {D : Datum p} {R : Type} [CommRing R] {b : Base D R} {N : ℕ}
    (M : Model b N) : IsSeparated M.s := by sorry
