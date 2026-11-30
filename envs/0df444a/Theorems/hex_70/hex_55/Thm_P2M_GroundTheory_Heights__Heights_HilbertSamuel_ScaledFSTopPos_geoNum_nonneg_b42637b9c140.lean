-- Prove2me | Theorems.hex_70.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_geoNum_nonneg_b42637b9c140
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_geoNum_nonneg_b42637b9c140
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:50:05.375247+00:00
-- url     : https://prove2.me/theorems/7055466e-fdf3-5ff0-8348-61ae3c938788
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos geo Num nonneg b42637b9c140: P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos geo Num nonneg b42637b9c140
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos geo Num nonneg b42637b9c140 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Scaled FSTop Pos geo Num nonneg b42637b9c140 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSTopPos.lean#L26-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PScaledFSTopPos.lean#L26-L36

import Mathlib
import Definitions.hex_5d.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsScaledFSTopPos
import Definitions.hex_37.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFSGeomDegPos
import Definitions.hex_1c.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralAgainstPositive
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
import Definitions.hex_37.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ArithVarZero
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_8e.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsAntisym
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ScaledFSTopPos
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_geoNum_nonneg_b42637b9c140 : ∀ (n : ℕ) (V : Ideal (MRing ι)) (a : Fin n → K → ℤ), (∀ j k, 0 ≤ a j k) →
    0 ≤ geoNum n V a
  := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ScaledFSTopPos».«geoNum_nonneg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_geoNum_nonneg_b42637b9c140
