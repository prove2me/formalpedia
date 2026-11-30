-- Prove2me | Theorems.hex_a9.hex_1f.Thm_Formalism_L2_Th1_GD_CharacterSeparation_norm_p_lt
-- name    : Formalism.L2.Th1.GD.CharacterSeparation.norm_p_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:08:40.166942+00:00
-- url     : https://prove2.me/theorems/a91f8f3f-24a0-4619-afc6-fef181f17460
-- title:
--   Character Separation: norm p lt
-- statement:
--   The Character Separation construction uses the norm p lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/AgreeOnAdjoin.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussianEigenFrames/GramFrameComposition/AgreeOnAdjoin.lean#L12-L17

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

theorem Formalism.L2.Th1.GD.CharacterSeparation.norm_p_lt (p : ℕ) [Fact p.Prime] : ‖(p : ℂ_[p])‖ < 1 := by sorry
