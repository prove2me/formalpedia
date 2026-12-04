-- Prove2me | Theorems.hex_d6.hex_2a.Thm_GlobalTheory_ExpFieldCompare_powVal_comb
-- name    : GlobalTheory.ExpFieldCompare.powVal_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:54:07.064042+00:00
-- url     : https://prove2.me/theorems/d62afcb7-0cc1-52c6-8e40-87625c185d6b
-- title:
--   Exp Field Compare: pow Val comb
-- statement:
--   The Exp Field Compare construction uses the pow Val comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsExpandsFScale.lean#L222-L232
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsExpandsFScale.lean#L222-L232

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (F : Type) [Field F] [Algebra (FractionRing R) F]

theorem GlobalTheory.ExpFieldCompare.powVal_comb {k n : ℕ} (c : Fin n → F) (σ : Fin n → U.SecK k) {Z : Scheme.{0}}
    (r : Z ⟶ (UnifPre.GF (G := G) F).left) (z : Z) {a : U.LG.L.ι} (ha : UnifPre.gFK (G := G) F (r z) ∈ U.LG.L.U a) :
    powVal (∑ i, c i • extendSec U F k (σ i) : GroupSec U F k) r z a =
      ∑ i, constVal (r ≫ groupBase G F) z (c i) * powVal (σ i) (r ≫ prGK G F) z a := by sorry
