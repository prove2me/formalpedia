-- Prove2me | Theorems.hex_b0.hex_b6.Thm_GlobalTheory_NoFixOne_act_Yv
-- name    : GlobalTheory.NoFixOne.act_Yv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:31.697496+00:00
-- url     : https://prove2.me/theorems/b0b63ab9-1f95-53ae-81e2-9b7da3e57f99
-- title:
--   No Fix One: act Yv
-- statement:
--   The No Fix One construction uses the act Yv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L153-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L153-L180

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}

theorem GlobalTheory.NoFixOne.act_Yv (v u : Fin Q → ℂ) (g : Pol P Q R S) :
    fockAct1 P Q R S (Yv v u) g =
      (∑ x : Fin S, (∑ a, v a • X (Sum.inr a, Sum.inr x)) * ∑ b, u b • pderiv (Sum.inr b, Sum.inr x) g)
      - (∑ x : Fin R, (∑ b, u b • X (Sum.inr b, Sum.inl x)) * ∑ a, v a • pderiv (Sum.inr a, Sum.inl x) g)
      + ((((S : ℂ) - R) / 2) * ∑ a, v a * u a) • g := by sorry
