-- Prove2me | Theorems.hex_9e.hex_64.Thm_UpperTheory_TP_RP_jointNe
-- name    : UpperTheory.TP.RP.jointNe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:23:32.682828+00:00
-- url     : https://prove2.me/theorems/9e64412f-83ca-5cb4-8843-a7af61179bb6
-- title:
--   RP: joint Ne
-- statement:
--   The RP construction uses the joint Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/JointNe.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/JointNe.lean#L13-L18

import Definitions.hex_ba.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_RightSub
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_12.hex_94.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_JointNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions UpperTheory.TP.RP

theorem UpperTheory.TP.RP.jointNe :
    ∀ {n d : ℕ} (h : n ≤ d) (μ : Fin n → ℕ), Antitone μ → joint h μ ≠ 0 := by sorry
