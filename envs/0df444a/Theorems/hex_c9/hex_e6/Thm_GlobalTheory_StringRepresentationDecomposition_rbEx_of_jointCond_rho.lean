-- Prove2me | Theorems.hex_c9.hex_e6.Thm_GlobalTheory_StringRepresentationDecomposition_rbEx_of_jointCond_rho
-- name    : GlobalTheory.StringRepresentationDecomposition.rbEx_of_jointCond_rho
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:07:36.55544+00:00
-- url     : https://prove2.me/theorems/c9e65db0-3e8d-5b5c-a044-50896b38e1c6
-- title:
--   String Representation Decomposition: rb Ex of joint Cond rho
-- statement:
--   The String Representation Decomposition construction uses the rb Ex of joint Cond rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResidualRankPartExistsOfJointCondition.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResidualRankPartExistsOfJointCondition.lean#L8-L14

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_e9.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidualRankPartExistsOfJointCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
open GlobalTheory GlobalTheory.StringRepresentationDecomposition

theorem GlobalTheory.StringRepresentationDecomposition.rbEx_of_jointCond_rho : ∀ D : D7, GlobalDatumResidualRepCondition D → RbEx D := by sorry
