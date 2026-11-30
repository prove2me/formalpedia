-- Prove2me | Theorems.hex_4f.hex_e7.Thm_GlobalTheory_RationalDiscrete_discreteTopology_GQ
-- name    : GlobalTheory.RationalDiscrete.discreteTopology_GQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:06:56.497873+00:00
-- url     : https://prove2.me/theorems/4fe7f59e-d027-5882-8042-d4a7efd6b498
-- title:
--   Rational Discrete: discrete Topology GQ
-- statement:
--   The Rational Discrete construction uses the discrete Topology GQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DiscreteTopologyRationalPointsHermitianSpace.lean#L71-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/DiscreteTopologyRationalPointsHermitianSpace.lean#L71-L72

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DiscreteTopologyRationalPointsHermitianSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory NumberField
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.RationalDiscrete
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.RationalDiscrete.discreteTopology_GQ : ∀ (D : D7) (V : HSp D), DiscreteTopology (GQ V) := by sorry
