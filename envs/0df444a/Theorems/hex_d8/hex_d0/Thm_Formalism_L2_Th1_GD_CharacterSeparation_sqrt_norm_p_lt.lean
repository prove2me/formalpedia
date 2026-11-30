-- Prove2me | Theorems.hex_d8.hex_d0.Thm_Formalism_L2_Th1_GD_CharacterSeparation_sqrt_norm_p_lt
-- name    : Formalism.L2.Th1.GD.CharacterSeparation.sqrt_norm_p_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T08:08:08.30557+00:00
-- url     : https://prove2.me/theorems/d8d02727-f35a-4662-81fe-6c4d1b1a5278
-- title:
--   Character Separation: sqrt norm p lt
-- statement:
--   The Character Separation construction uses the sqrt norm p lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/AgreeOnAdjoin.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/AgreeOnAdjoin.lean#L19-L20

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.GD.CharacterSeparation

theorem Formalism.L2.Th1.GD.CharacterSeparation.sqrt_norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ ^ (1 / 2 : ℝ) < 1 := by sorry
