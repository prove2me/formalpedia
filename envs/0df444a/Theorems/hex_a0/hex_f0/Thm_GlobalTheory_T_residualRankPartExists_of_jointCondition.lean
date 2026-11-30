-- Prove2me | Theorems.hex_a0.hex_f0.Thm_GlobalTheory_T_residualRankPartExists_of_jointCondition
-- name    : GlobalTheory.T.residualRankPartExists_of_jointCondition
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:23:37.381546+00:00
-- url     : https://prove2.me/theorems/a0f0eb59-2c65-446e-92d8-b36999148deb
-- title:
--   T: residual Rank Part Exists of joint Condition
-- statement:
--   The T construction uses the residual Rank Part Exists of joint Condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResidualRankPartExistsOfJointConditionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResidualRankPartExistsOfJointConditionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_e9.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidualRankPartExistsOfJointCondition
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_96.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidualRankPartExistsOfJointConditionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residualRankPartExists_of_jointCondition : ∀ D : D7, GlobalDatumResidualRepCondition D → RbEx D := by sorry
