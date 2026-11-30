-- Prove2me | Theorems.hex_58.hex_b0.Thm_Formalism_L2_Th1_GD_sum_sum_prod_three
-- name    : Formalism.L2.Th1.GD.sum_sum_prod_three
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:13:51.599546+00:00
-- url     : https://prove2.me/theorems/58b05576-ba8a-43af-a62a-e68635dc46de
-- title:
--   GD: sum sum prod three
-- statement:
--   The GD construction uses the sum sum prod three property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Tensor.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/Tensor.lean#L15-L19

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

theorem Formalism.L2.Th1.GD.sum_sum_prod_three {K : Type} [CommRing K] {J₁ J₂ J₃ : Type} [Fintype J₁] [Fintype J₂] [Fintype J₃]
    (A : J₁ → J₁ → K) (B : J₂ → J₂ → K) (C : J₃ → J₃ → K) :
    ∑ j : J₁ × J₂ × J₃, ∑ k : J₁ × J₂ × J₃, A j.1 k.1 * (B j.2.1 k.2.1 * C j.2.2 k.2.2) =
      (∑ a, ∑ a', A a a') * ((∑ l, ∑ l', B l l') * (∑ r, ∑ r', C r r')) := by sorry
