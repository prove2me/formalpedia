-- Prove2me | Theorems.hex_b6.hex_9c.Thm_Formalism_L2_Th1_E_unitAtAlt_disc_comb
-- name    : Formalism.L2.Th1.E.unitAtAlt.disc_comb
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:52:12.601741+00:00
-- url     : https://prove2.me/theorems/b69cd545-3995-542e-9335-35058ccc0759
-- title:
--   unit At Alt: disc comb
-- statement:
--   The unit At Alt construction uses the disc comb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L104-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/TorsionTranslationPowers/NonsingularJetNorms/NonsingularNorm.lean#L104-L124

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [Field K] (W : WeierstrassCurve K)
set_option maxHeartbeats 800000

theorem Formalism.L2.Th1.E.unitAtAlt.disc_comb (x y : K) (h : W.toAffine.Equation x y) :
    W.Δ =
      (2 * y + W.a₁ * x + W.a₃) *
        (-(W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 *
            (-W.a₁ * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
              (W.a₂ + 3 * x) * (2 * y + W.a₁ * x + W.a₃)) -
          8 * W.a₁ * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
              W.a₁ * (2 * y + W.a₁ * x + W.a₃)) ^ 2 -
          27 * (2 * y + W.a₁ * x + W.a₃) ^ 3 +
          9 * (W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) *
            (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) + W.a₁ * (2 * y + W.a₁ * x + W.a₃)) *
            (2 * y + W.a₁ * x + W.a₃)) +
      (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) *
        ((W.a₁ ^ 2 + 4 * (W.a₂ + 3 * x)) ^ 2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) -
          16 * (2 * (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) +
              W.a₁ * (2 * y + W.a₁ * x + W.a₃)) ^ 2) := by sorry
