-- Prove2me | Theorems.hex_91.hex_78.Thm_UpperTheory_V_Cu_IrrKey_tnP_off
-- name    : UpperTheory.V.Cu.IrrKey.tnP_off
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:22:11.7788+00:00
-- url     : https://prove2.me/theorems/91781d8e-d7ad-47c4-b4a6-5b48fbfa7e8f
-- title:
--   Irr Key: tn P off
-- statement:
--   The Irr Key construction uses the tn P off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L34-L38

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

theorem UpperTheory.V.Cu.IrrKey.tnP_off (X B : Matrix (Fin 2) (Fin 2) K) (h : B 1 1 = -B 0 0 ∧ B 1 0 = -B 0 1) (x : Fin 2 → K) :
    tn X B *ᵥ (Pm *ᵥ x) = (B 0 0 + B 0 1) • (Mm *ᵥ (X *ᵥ x)) := by sorry
