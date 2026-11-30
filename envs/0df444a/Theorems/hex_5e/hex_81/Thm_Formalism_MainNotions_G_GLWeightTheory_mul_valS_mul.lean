-- Prove2me | Theorems.hex_5e.hex_81.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_valS_mul
-- name    : Formalism.MainNotions.G.GLWeightTheory.mul_valS_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:41:16.896537+00:00
-- url     : https://prove2.me/theorems/5e81e64e-7340-59e6-bb32-34229112fd63
-- title:
--   GLWeight Theory: mul val S mul
-- statement:
--   The GLWeight Theory construction uses the mul val S mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MulLaurentSup.lean#L144-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/MulLaurentSup.lean#L144-L149

import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_82.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MulLaurentSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.mul_valS_mul {R : Type*} [Field R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S : Set ι)
    (F G : MvPolynomial (ι × Fin n) R) : valS LL S (F * G) = valS LL S F + valS LL S G := by sorry
