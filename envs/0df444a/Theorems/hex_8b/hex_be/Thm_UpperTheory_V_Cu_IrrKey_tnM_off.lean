-- Prove2me | Theorems.hex_8b.hex_be.Thm_UpperTheory_V_Cu_IrrKey_tnM_off
-- name    : UpperTheory.V.Cu.IrrKey.tnM_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:18:23.879866+00:00
-- url     : https://prove2.me/theorems/8bbef2aa-885a-4171-b490-48a642434e92
-- title:
--   Irr Key: tn M off
-- statement:
--   The Irr Key construction uses the tn M off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L40-L44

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

theorem UpperTheory.V.Cu.IrrKey.tnM_off (X B : Matrix (Fin 2) (Fin 2) K) (h : B 1 1 = -B 0 0 ∧ B 1 0 = -B 0 1) (x : Fin 2 → K) :
    tn X B *ᵥ (Mm *ᵥ x) = (B 0 0 - B 0 1) • (Pm *ᵥ (X *ᵥ x)) := by sorry
