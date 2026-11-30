-- Prove2me | Theorems.hex_4a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_G_T0_regVert_valuationRing
-- name    : ReciprocityTheory.ChartRestriction.G.T0.regVert_valuationRing
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T12:30:32.482803+00:00
-- url     : https://prove2.me/theorems/4a4a8cce-85f1-4650-829d-1313d22ba227
-- title:
--   T0: reg Vert valuation Ring
-- statement:
--   The T0 construction uses the reg Vert valuation Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/RegVert.lean#L33-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/HeightTheory/RegVert.lean#L33-L99

import Mathlib
import Definitions.hex_78.hex_c9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegAVpt
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.T0
open IsLocalRing

theorem ReciprocityTheory.ChartRestriction.G.T0.regVert_valuationRing {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (P : Ideal A) [P.IsPrime] (hP : P.height = 1) :
    ValuationRing (Localization.AtPrime P) := by sorry
