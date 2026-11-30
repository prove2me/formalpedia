-- Prove2me | Theorems.hex_bd.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_mul_69e0b314e16a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_mul_69e0b314e16a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:57:07.080715+00:00
-- url     : https://prove2.me/theorems/bd281af7-f07d-4fe2-97fc-f6441aac5b60
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative mh mul 69e0b314e16a: P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative mh mul 69e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative mh mul 69e0b314e16a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Arithmetic Volume Multiplicative mh mul 69e0b314e16a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsFormOfMemChartRingZ.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsFormOfMemChartRingZ.lean#L19-L24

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_mul_69e0b314e16a {f g : MRing ι} {a b : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g b) :
    IsMultiHomog (f * g) (a + b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ArithmeticVolumeMultiplicative».«mh_mul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ArithmeticVolumeMultiplicative_mh_mul_69e0b314e16a
