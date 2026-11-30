-- Prove2me | Theorems.hex_96.hex_ad.Thm_Formalism_MainNotions_LemmaBAlt_divided_power_zero_of_gl_action_zero
-- name    : Formalism.MainNotions.LemmaBAlt.divided_power_zero_of_gl_action_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T20:15:00.738994+00:00
-- url     : https://prove2.me/theorems/96ad0e28-2f76-579c-becf-bd6e74987b27
-- title:
--   Lemma BAlt: divided power zero of gl action zero
-- statement:
--   The Lemma BAlt construction uses the divided power zero of gl action zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L434-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/DividedPowerZeroOfGlActionZero.lean#L434-L445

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

theorem Formalism.MainNotions.LemmaBAlt.divided_power_zero_of_gl_action_zero {ι : Type*} [Fintype ι] {n : ℕ} (LL : Letters ι) (S : Set ι) (a b : Fin n) (hab : a ≠ b)
    (G : MvPolynomial (ι × Fin n) ℤ) (hG : glAct ℤ LL S a b G = 0) (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    divPow R LL S a b k (MvPolynomial.map (Int.castRingHom R) G) = 0 := by sorry
