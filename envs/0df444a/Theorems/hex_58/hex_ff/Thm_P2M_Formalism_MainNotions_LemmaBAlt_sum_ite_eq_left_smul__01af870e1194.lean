-- Prove2me | Theorems.hex_58.hex_ff.Thm_P2M_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul__01af870e1194
-- name    : P2M_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul__01af870e1194
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:04:12.189155+00:00
-- url     : https://prove2.me/theorems/58ff0599-ad8d-5533-9871-ab98fd76ad62
-- title:
--   P2 M Formalism Main Notions Lemma BAlt sum ite eq left smul  01af870e1194: P2 M Formalism Main Notions Lemma BAlt sum ite eq left smul  01af870e1194
-- statement:
--   The P2 M Formalism Main Notions Lemma BAlt sum ite eq left smul  01af870e1194 construction uses the P2 M Formalism Main Notions Lemma BAlt sum ite eq left smul  01af870e1194 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L633-L638
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L633-L638

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem P2M_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul__01af870e1194 {n : ℕ} {P F : Type*} [CommRing P] [AddCommGroup F] [Module P F] (x : Fin n → P) (a : Fin n)
    (A : Module.End P F) (K : F) : ∑ m, x m • ((if m = a then A else 0 : Module.End P F) K) = x a • A K := by sorry

alias «Formalism».«MainNotions».«LemmaBAlt».«sum_ite_eq_left_smul'» := P2M_Formalism_MainNotions_LemmaBAlt_sum_ite_eq_left_smul__01af870e1194
