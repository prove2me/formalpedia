-- Prove2me | Theorems.hex_7b.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mConeMap_num_767d856b2ea6
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mConeMap_num_767d856b2ea6
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:18:05.015234+00:00
-- url     : https://prove2.me/theorems/7b07ecb4-397b-5dde-ab9b-9c2cd5ed4313
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt m Cone Map num 767d856b2ea6: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt m Cone Map num
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt m Cone Map num 767d856b2ea6 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Module Cycle Alt m Cone Map num 767d856b2ea6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockModuleCycle.lean#L89-L92

import Mathlib
import Definitions.hex_18.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockModuleCycle
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_75.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_DimOfMinimal
import Definitions.hex_3a.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockModuleCycle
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockModuleCycleAlt
variable {Ω : Type} [Field Ω] {κ : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mConeMap_num_767d856b2ea6 [Fintype κ] (x x' : Ix κ → Ω) (l : Ix κ → ℤ) :
    mConeMap (ι := FinTwoTypeFamily κ) (pair x x') (twoBlockNum l) =
      MvPolynomial.C (∑ j, (l j : Ω) * x' j) * MvPolynomial.X 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockModuleCycleAlt».«mConeMap_num» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockModuleCycleAlt_mConeMap_num_767d856b2ea6
