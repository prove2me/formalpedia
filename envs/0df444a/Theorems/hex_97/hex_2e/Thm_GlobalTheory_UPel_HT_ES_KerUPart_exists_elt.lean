-- Prove2me | Theorems.hex_97.hex_2e.Thm_GlobalTheory_UPel_HT_ES_KerUPart_exists_elt
-- name    : GlobalTheory.UPel.HT.ES.KerUPart.exists_elt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:40:56.184939+00:00
-- url     : https://prove2.me/theorems/972e5667-e954-5c54-bec1-57640c8090f9
-- title:
--   Ker UPart: exists elt
-- statement:
--   The Ker UPart construction uses the exists elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroOfIsUnit.lean#L15-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroOfIsUnit.lean#L15-L32

import Mathlib
import Definitions.hex_90.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsTjCorrDiagModel
import Definitions.hex_a6.hex_6c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsStableFlag
import Definitions.hex_34.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionSubgroupSchemes
import Definitions.hex_eb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramRightMulActionLaws
import Definitions.hex_9d.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OverSchemeGrpObjOfMonoFactor
import Definitions.hex_d7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES GlobalTheory.IwLevel
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
set_option autoImplicit false
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES GlobalTheory.UPel.HT.ES.KerUPart

theorem GlobalTheory.UPel.HT.ES.KerUPart.exists_elt {O : Type} [CommRing O] (I J : Ideal O) (q : O) (h : IsCoprime I J)
    (hq : I * J ≤ Ideal.span {q}) (E : ℕ) :
    ∃ α : O, (∀ a ∈ I ^ E, ∃ u v, a = u * α + v * q ^ E) ∧ ∀ e : ℕ, ∃ a ∈ I ^ e, ∃ v, α = a + v * q ^ E := by sorry
