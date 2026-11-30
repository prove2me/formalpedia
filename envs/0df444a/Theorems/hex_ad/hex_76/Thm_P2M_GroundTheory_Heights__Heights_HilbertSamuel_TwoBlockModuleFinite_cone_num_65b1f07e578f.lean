-- Prove2me | Theorems.hex_ad.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_num_65b1f07e578f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_num_65b1f07e578f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:25:57.269163+00:00
-- url     : https://prove2.me/theorems/ad767968-f0d4-5259-bd4f-f1b02ffe5c0a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone num 65b1f07e578f: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone num 65b1f07e578f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone num 65b1f07e578f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Finite cone num 65b1f07e578f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleFinite.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleFinite.lean#L27-L33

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_num_65b1f07e578f (x x' : Ix κ → Ω) (l : Ix κ → ℤ) :
    mConeMap (pair x x') (twoBlockNum l) = MvPolynomial.C (∑ j, (l j : Ω) * x' j) * X 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockModuleFinite».«cone_num» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleFinite_cone_num_65b1f07e578f
