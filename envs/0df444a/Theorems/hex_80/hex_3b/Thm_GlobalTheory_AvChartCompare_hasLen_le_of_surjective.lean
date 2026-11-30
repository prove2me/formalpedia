-- Prove2me | Theorems.hex_80.hex_3b.Thm_GlobalTheory_AvChartCompare_hasLen_le_of_surjective
-- name    : GlobalTheory.AvChartCompare.hasLen_le_of_surjective
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:45:12.279394+00:00
-- url     : https://prove2.me/theorems/803bdd0d-8cad-589c-ac74-044535dab9d5
-- title:
--   Av Chart Compare: has Len le of surjective
-- statement:
--   The Av Chart Compare construction uses the has Len le of surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HasFinColengthOfHasLen.lean#L45-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HasFinColengthOfHasLen.lean#L45-L89

import Mathlib
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_90.hex_25.Def_ReciprocityTheory_DualLattices_ProdDvdOfIso
import Definitions.hex_62.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_LieMatrixCoordinates
import Definitions.hex_b4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NotIsUnitNatCastOfIsLocalHom
import Definitions.hex_1c.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscriminantGramUnit
import Definitions.hex_b7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpExistsEqAdd
import Definitions.hex_6c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IdempotentEmbeddingsCard
import Definitions.hex_94.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasFinColengthOfHasLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.PGsh.Up
open GlobalTheory.IndefiniteRowSideFullHecke.LieMatrixCoordinates GlobalTheory.TorsionCompare NumberField
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AvChartCompare
variable {O : Type} [CommRing O] {d : ℕ}
variable {C : Type} [Field C] (v : Valuation C NNReal) [Algebra O C]
variable {v}

theorem GlobalTheory.AvChartCompare.hasLen_le_of_surjective (hv : v.Integers O) {M N : Type} [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N] (π : M →ₗ[O] N) (hπ : Function.Surjective π) {x y : NNReal}
    (hx : HasLen v O M x) (hy : HasLen v O N y) : x ≤ y := by sorry
