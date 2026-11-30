-- Prove2me | Theorems.hex_a0.hex_3d.Thm_UpperTheory_V_Cu_IrrKey_tnP_on
-- name    : UpperTheory.V.Cu.IrrKey.tnP_on
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:21:57.01849+00:00
-- url     : https://prove2.me/theorems/a03d9ea1-290f-5927-a204-cf34480f7b57
-- title:
--   Irr Key: tn P on
-- statement:
--   The Irr Key construction uses the tn P on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L22-L26

import Mathlib
import Definitions.hex_3c.hex_9f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_IrrKey
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open UpperTheory UpperTheory.V UpperTheory.V.Cu UpperTheory.V.Cu.IrrKey
variable {K : Type} [Field K]

theorem UpperTheory.V.Cu.IrrKey.tnP_on (X B : Matrix (Fin 2) (Fin 2) K) (h : B 1 1 = B 0 0 ∧ B 1 0 = B 0 1) (x : Fin 2 → K) :
    tn X B *ᵥ (Pm *ᵥ x) = (B 0 0 + B 0 1) • (Pm *ᵥ (X *ᵥ x)) := by sorry
