-- Prove2me | Theorems.hex_76.hex_85.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_le_of_add_one_le__81c3f4a099b5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_le_of_add_one_le__81c3f4a099b5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:25:31.520168+00:00
-- url     : https://prove2.me/theorems/7685602d-c77f-584d-ba1c-91c99d3bd33f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite le of add one le  81c3f4a099b5: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite le of add one le
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite le of add one le  81c3f4a099b5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite le of add one le  81c3f4a099b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleFinite.lean#L48-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleFinite.lean#L48-L61

import Mathlib
import Definitions.hex_12.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleFinite
import Definitions.hex_b4.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockCycleExpand
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_1c.hex_40.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_TwoLeKrullDimOfRelevantPrime
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_3a.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleFinite
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_le_of_add_one_le__81c3f4a099b5 {a : WithBot ℕ∞} {n : ℕ} (h : a + 1 ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) :
    a ≤ ((n : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockModuleFinite».«le_of_add_one_le'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_le_of_add_one_le__81c3f4a099b5
