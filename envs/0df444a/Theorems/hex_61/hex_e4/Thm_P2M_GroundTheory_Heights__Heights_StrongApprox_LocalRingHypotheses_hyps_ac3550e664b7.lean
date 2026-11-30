-- Prove2me | Theorems.hex_61.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_StrongApprox_LocalRingHypotheses_hyps_ac3550e664b7
-- name    : P2M_GroundTheory_Heights__Heights_StrongApprox_LocalRingHypotheses_hyps_ac3550e664b7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:38:58.09995+00:00
-- url     : https://prove2.me/theorems/61e431b3-82dd-5be6-9632-17c67ba2026d
-- title:
--   P2 M Ground Theory Heights  Heights Strong Approx Local Ring Hypotheses hyps ac3550e664b7: P2 M Ground Theory Heights  Heights Strong Approx Local Ring Hypotheses hyps ac3550e664b7
-- statement:
--   The P2 M Ground Theory Heights  Heights Strong Approx Local Ring Hypotheses hyps ac3550e664b7 construction uses the P2 M Ground Theory Heights  Heights Strong Approx Local Ring Hypotheses hyps ac3550e664b7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StrongApproximation/Statements.lean#L486-L488
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StrongApproximation/Statements.lean#L486-L488

import Mathlib
import Definitions.hex_0a.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_SAOpenStatement
import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_67.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_DenseRangeFiniteAdele
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_f0.hex_40.Def_GroundTheory_HeightsAndTheta_Theta_GaussianExample
import Definitions.hex_40.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_Statements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.StrongApprox
open Matrix NumberField IsDedekindDomain TensorProduct Topology ReciprocityTheory.ChartRestriction.G.SA
open QuadraticAlgebra GroundTheory.Heights₂.Theta GroundTheory.Automorphic
attribute [local instance] topAE
attribute [local instance] isModuleTopology_AE

theorem P2M_GroundTheory_Heights__Heights_StrongApprox_LocalRingHypotheses_hyps_ac3550e664b7 :
    Module.finrank ℚ GaussQ = 2 ∧ conj ℚ GaussQ ≠ 1 ∧ Nonempty (HeightOneSpectrum (𝓞 ℚ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«StrongApprox».«LocalRingHypotheses».«hyps» := P2M_GroundTheory_Heights__Heights_StrongApprox_LocalRingHypotheses_hyps_ac3550e664b7
