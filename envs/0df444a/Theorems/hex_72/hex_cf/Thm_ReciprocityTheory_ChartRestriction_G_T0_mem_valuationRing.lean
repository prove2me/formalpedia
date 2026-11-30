-- Prove2me | Theorems.hex_72.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_T0_mem_valuationRing
-- name    : ReciprocityTheory.ChartRestriction.G.T0.mem_valuationRing
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T14:35:43.767388+00:00
-- url     : https://prove2.me/theorems/72cfbd9a-f090-42bc-b1a4-8fc90015eb9b
-- title:
--   T0: mem valuation Ring
-- statement:
--   The T0 construction uses the mem valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/AlgebraicIndependentResidueOfIsUnit.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/AlgebraicIndependentResidueOfIsUnit.lean#L11-L13

import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_da.hex_96.Def_ReciprocityTheory_SemistableReduction_GaussValExists
import Definitions.hex_e2.hex_50.Def_ReciprocityTheory_SemistableReduction_GaussValLeIffDivMem
import Definitions.hex_19.hex_75.Def_ReciprocityTheory_SemistableReduction_GaussIndepOfLeTrdeg
import Definitions.hex_03.hex_bc.Def_ReciprocityTheory_SemistableReduction_IntegralClosureRankAndResidueTrdegLe
import Definitions.hex_23.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_AlgebraicIndependentResidueOfIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open MvPolynomial

theorem ReciprocityTheory.ChartRestriction.G.T0.mem_valuationRing {E : Type} [Field E] (v : AddValuation E (WithTop ℤ)) (x : E) :
    x ∈ vRing v ↔ 0 ≤ v x := by sorry
