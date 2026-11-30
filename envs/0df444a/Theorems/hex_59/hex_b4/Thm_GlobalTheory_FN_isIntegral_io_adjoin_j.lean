-- Prove2me | Theorems.hex_59.hex_b4.Thm_GlobalTheory_FN_isIntegral_io_adjoin_j
-- name    : GlobalTheory.FN.isIntegral_io_adjoin_j
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:20:27.123258+00:00
-- url     : https://prove2.me/theorems/59b49e46-20ec-4543-b02f-8e1fa753d9f6
-- title:
--   FN: is Integral io adjoin j
-- statement:
--   The FN construction uses the is Integral io adjoin j property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionFieldIsAlgebraicAdjoinJInvariant.lean#L34-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FractionFieldIsAlgebraicAdjoinJInvariant.lean#L34-L65

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_29.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOverJInvariantOfHasSomeLevelOverStatement
import Definitions.hex_cf.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionRingOverIffHasSomeLevelOverStatement
import Definitions.hex_da.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldIsAlgebraicAdjoinJInvariant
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
open GlobalTheory GlobalTheory.FN

theorem GlobalTheory.FN.isIntegral_io_adjoin_j (Ω : Type) [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε)
    (a : ring ε.range) (ha : (a : ℍ → ℂ) = jT) (b : ring ε.range) :
    IsIntegral (IntermediateField.adjoin Ω {T.io a}) (T.io b) := by sorry
