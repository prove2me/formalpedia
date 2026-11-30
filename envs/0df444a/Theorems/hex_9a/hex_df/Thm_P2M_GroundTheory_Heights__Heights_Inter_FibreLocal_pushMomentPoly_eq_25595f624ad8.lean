-- Prove2me | Theorems.hex_9a.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_pushMomentPoly_eq_25595f624ad8
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_pushMomentPoly_eq_25595f624ad8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:16.882526+00:00
-- url     : https://prove2.me/theorems/9adfaabf-82bf-516d-8047-6afafc1fd547
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local push Moment Poly eq 25595f624ad8: P2 M Ground Theory Heights  Heights Inter Fibre Local push Moment Poly eq 25595f624ad8
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local push Moment Poly eq 25595f624ad8 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local push Moment Poly eq 25595f624ad8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L123-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L123-L154

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_pushMomentPoly_eq_25595f624ad8 (k : ℕ) (hk : 1 ≤ k) :
    pushMomentPoly k = -(∑ i, X i ^ 2) ^ (k - 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«pushMomentPoly_eq» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_pushMomentPoly_eq_25595f624ad8
