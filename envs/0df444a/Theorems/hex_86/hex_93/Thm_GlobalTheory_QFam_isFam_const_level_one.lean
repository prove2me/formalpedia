-- Prove2me | Theorems.hex_86.hex_93.Thm_GlobalTheory_QFam_isFam_const_level_one
-- name    : GlobalTheory.QFam.isFam_const_level_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:08:50.164895+00:00
-- url     : https://prove2.me/theorems/86931d0a-9293-4846-9014-e21f92b32be8
-- title:
--   QFam: is Fam const level one
-- statement:
--   The QFam construction uses the is Fam const level one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFamConstLevelOne.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFamConstLevelOne.lean#L30-L33

import Mathlib
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFamConstLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF IsTauOf)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.QFam

theorem GlobalTheory.QFam.isFam_const_level_one (ι : Type) (act : ι → SL(2, ℤ) → ι) :
    (∀ (k : ℤ) (F : ℍ → ℂ), IsMF k F → IsFam act k fun _ => F) ∧ IsFam act 4 (fun _ => ⇑E₄) ∧
      IsFam act 6 (fun _ => ⇑E₆) ∧ IsFam act 12 fun _ => DD := by sorry
