-- Prove2me | Theorems.hex_9f.hex_92.Thm_GlobalTheory_FN_Lag_hasQ_zero
-- name    : GlobalTheory.FN.Lag.hasQ_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:00:15.985135+00:00
-- url     : https://prove2.me/theorems/9f923e64-e57b-4a13-afa5-df40cc4670bb
-- title:
--   Lag: has Q zero
-- statement:
--   The Lag construction uses the has Q zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjugateFamilyOfInjective.lean#L40-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsConjugateFamilyOfInjective.lean#L40-L43

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_19.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSLTwoPermutedModularFamilyAlgebraClosureStatement
import Definitions.hex_64.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSLTwoPermutedModularFamilyIffValuesStatement
import Definitions.hex_f9.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQMdifferentiableAndIsBoundedAtImInftyStatement
import Definitions.hex_12.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUniqueStatement
import Definitions.hex_c3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QExpansionsCoeffwiseConjugateRingClosureStatement
import Definitions.hex_36.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoeffwiseConjugateOfIntegralQuotientStatement
import Definitions.hex_3f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicMulEqZeroIffStatement
import Definitions.hex_1b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFormSymmetricFunctionDecompStatement
import Definitions.hex_85.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjLevelOneStatement
import Definitions.hex_5e.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PermutedModularFamilyMonicPolyCoeffInvariantStatement
import Definitions.hex_9c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsConjugateFamilyOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
noncomputable section
open GlobalTheory GlobalTheory.FN GlobalTheory.FN.Lag

theorem GlobalTheory.FN.Lag.hasQ_zero (N : ℕ) : HasQ N (0 : ℍ → ℂ) (fun _ => 0) := by sorry
