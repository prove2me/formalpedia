-- Prove2me | Theorems.hex_a2.hex_63.Thm_GlobalTheory_FN_exists_isExp
-- name    : GlobalTheory.FN.exists_isExp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:27:34.958013+00:00
-- url     : https://prove2.me/theorems/a263c328-328d-43c4-b8cb-f70519b88a18
-- title:
--   FN: exists is Exp
-- statement:
--   The FN construction uses the exists is Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCuspExpansionAtInfinityOfSomeLevel.lean#L16-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsCuspExpansionAtInfinityOfSomeLevel.lean#L16-L47

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_a7.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspExpansionDiscriminantIntegerLeadingOneStatement
import Definitions.hex_59.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCuspExpansionAtInfinityPropertiesStatement
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FnHahnSeriesOfHasQStatement
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCuspExpansionAtInfinityOfSomeLevel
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

theorem GlobalTheory.FN.exists_isExp : ∀ (Ω : Type) [Field Ω] (ε : Ω →+* ℂ) (f : ℍ → ℂ), InR ε.range f →
    ∃ h : HahnSeries ℚ Ω, IsExp ε f h := by sorry
