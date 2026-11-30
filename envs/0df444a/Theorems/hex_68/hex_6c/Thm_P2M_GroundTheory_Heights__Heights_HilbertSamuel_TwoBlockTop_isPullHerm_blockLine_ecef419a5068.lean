-- Prove2me | Theorems.hex_68.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_isPullHerm_blockLine_ecef419a5068
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_isPullHerm_blockLine_ecef419a5068
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:26:01.777129+00:00
-- url     : https://prove2.me/theorems/686c52bf-43e9-51b3-812d-4aa95d20f468
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Top is Pull Herm block Line ecef419a5068: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Top is Pull Herm block Line ecef419a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Top is Pull Herm block Line ecef419a5068 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Top is Pull Herm block Line ecef419a5068 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockTop.lean#L21-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockTop.lean#L21-L32

import Mathlib
import Definitions.hex_87.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockTop
import Definitions.hex_71.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCoordArithOfFnField
import Definitions.hex_6a.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
import Definitions.hex_53.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsMetricTransportSmooth
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_63.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMixSt
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d9.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockTop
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.TwoBlockTop
variable {κ : Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_isPullHerm_blockLine_ecef419a5068 [Fintype κ] (m : ConeMetric ℂ (Ix κ)) (b : Fin 2) :
    IsPullHerm (blkOf b) (blkV κ b) (HermLine.ofCone m) (blockLine m b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockTop».«isPullHerm_blockLine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockTop_isPullHerm_blockLine_ecef419a5068
