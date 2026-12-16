-- Prove2me | Theorems.hex_5a.hex_64.Thm_GlobalTheory_Mum_exists_chart_affineOpen
-- name    : GlobalTheory.Mum.exists_chart_affineOpen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:57:05.525414+00:00
-- url     : https://prove2.me/theorems/5a64dcd5-7f72-5b2f-96a3-50705ea72bcd
-- title:
--   Mum: exists chart affine Open
-- statement:
--   The Mum construction uses the exists chart affine Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAtClosedFibreOfRegularAtAllTraits.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralAtClosedFibreOfRegularAtAllTraits.lean#L20-L26

import Mathlib
import Definitions.hex_c1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValEq
import Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericChartFunctionsFractionsSmoothStatement
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfSmoothGeomIrreducibleOverModificatioStatement
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyNoetherianOfSmoothOverModificationStatement
import Definitions.hex_41.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulIsIntegralElemOfForallDiscreteValuationStatement
import Definitions.hex_32.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtBasicOpenOfIntegralMulChartValueStatement
import Definitions.hex_a4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartValueMemDominatingValuationSubringStatement
import Definitions.hex_7c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralAtClosedFibreOfRegularAtAllTraits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum

theorem GlobalTheory.Mum.exists_chart_affineOpen {R : Type} [CommRing R] [IsDomain R] (M : Modif R) (G : Over M.S) (L : LB G.left)
    (hL : L.IsLB) (x : G.left) : ∃ (j : L.ι) (U : M.S.Opens) (W : G.left.Opens) (_ : W ≤ L.U j) (_ : W ≤ G.hom ⁻¹ᵁ U),
      x ∈ W ∧ IsAffineOpen W ∧ IsAffineOpen U := by sorry
