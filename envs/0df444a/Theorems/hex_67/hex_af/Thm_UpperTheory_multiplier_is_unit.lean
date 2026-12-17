-- Prove2me | Theorems.hex_67.hex_af.Thm_UpperTheory_multiplier_is_unit
-- name    : UpperTheory.multiplier_is_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:19.752457+00:00
-- url     : https://prove2.me/theorems/67afed67-c821-51a5-8d80-5c48ebbc058c
-- title:
--   Upper Theory: multiplier is unit
-- statement:
--   The Upper Theory construction uses the multiplier is unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MultiplierIsUnit.lean#L191-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/MultiplierIsUnit.lean#L191-L191

import Mathlib
import Definitions.hex_ef.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_FinModel
import Definitions.hex_1c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntAfIntCast
import Definitions.hex_72.hex_f9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplierIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes GlobalTheory.LKGeo.MultScale
open UpperTheory.Gal.Int.Geo
open scoped TensorProduct

theorem UpperTheory.multiplier_is_unit : MultUnit := by sorry
