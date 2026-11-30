-- Prove2me | Theorems.hex_a7.hex_d4.Thm_GlobalTheory_PsChar_apply_eq_zero_of_isNilpotent
-- name    : GlobalTheory.PsChar.apply_eq_zero_of_isNilpotent
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:32.921448+00:00
-- url     : https://prove2.me/theorems/a7d4a8d1-7e59-4490-9598-109b336e8e4f
-- title:
--   Ps Char: apply eq zero of is Nilpotent
-- statement:
--   The Ps Char construction uses the apply eq zero of is Nilpotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotent.lean#L39-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PseudoCharacterEqZeroOfIsNilpotent.lean#L39-L55

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_ae.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPsCharOne
import Definitions.hex_6b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PseudoCharacterEqZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PsChar

theorem GlobalTheory.PsChar.apply_eq_zero_of_isNilpotent (k R : Type) [Field k] [CharZero k] [Ring R] [Algebra k R] (d : ℕ)
    (T : R →ₗ[k] k) (hT : IsPsChar d (fun x => T x)) (x : R) (hx : IsNilpotent x) : T x = 0 := by sorry
