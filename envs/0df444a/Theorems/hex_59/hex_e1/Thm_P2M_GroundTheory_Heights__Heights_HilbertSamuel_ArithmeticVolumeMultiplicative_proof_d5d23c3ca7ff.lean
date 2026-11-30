-- Prove2me | Theorems.hex_59.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_proof_d5d23c3ca7ff
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_proof_d5d23c3ca7ff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:17.140101+00:00
-- url     : https://prove2.me/theorems/59e1c848-fd90-4ff6-9775-08ae68f6c358
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative proof d5d23c3ca7ff: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative proof d5d23c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative proof d5d23c3ca7ff construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative proof d5d23c3ca7ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsFormOfMemChartRingZ.lean#L189-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsFormOfMemChartRingZ.lean#L189-L346

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_c2.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingWeight
import Definitions.hex_25.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwistIntersectionInt
import Definitions.hex_4a.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsUnitApprox
import Definitions.hex_80.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsConstantsRegular
import Definitions.hex_6a.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsFormOfMemChartRingZ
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ArithmeticVolumeMultiplicative
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_proof_d5d23c3ca7ff (hG3 : G3.Statement) (hW : EmbeddingWeight.Statement) (hT : TwistIntersectionInt.Statement)
    (hU : UnitApprox.Statement) (hR : ConstantsRegular.Statement) : ArithmeticVolumeMultiplicative.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeMultiplicative».«proof» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_proof_d5d23c3ca7ff
