-- Prove2me | Theorems.hex_b0.hex_f9.Thm_Formalism_L2_Th1_GD_sum_sum_prod_two
-- name    : Formalism.L2.Th1.GD.sum_sum_prod_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T08:15:02.497362+00:00
-- url     : https://prove2.me/theorems/b0f97ad8-7bbe-4904-a189-f8f28add7920
-- title:
--   GD: sum sum prod two
-- statement:
--   The GD construction uses the sum sum prod two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Tensor.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Tensor.lean#L8-L13

import Definitions.hex_3c.hex_0f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementG
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD

theorem Formalism.L2.Th1.GD.sum_sum_prod_two {K : Type} [CommRing K] {J₁ J₂ : Type} [Fintype J₁] [Fintype J₂]
    (A : J₁ → J₁ → K) (B : J₂ → J₂ → K) :
    ∑ j : J₁ × J₂, ∑ k : J₁ × J₂, A j.1 k.1 * B j.2 k.2 =
      (∑ a, ∑ a', A a a') * (∑ l, ∑ l', B l l') := by sorry
