-- Prove2me | Theorems.hex_c9.hex_62.Thm_UpperTheory_V_Cu_IrrKey_dec
-- name    : UpperTheory.V.Cu.IrrKey.dec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:18:21.957826+00:00
-- url     : https://prove2.me/theorems/c962d4ba-eab8-4a5a-9260-285df302ed60
-- title:
--   Irr Key: dec
-- statement:
--   The Irr Key construction uses the dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L52-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/IrrKey.lean#L52-L59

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

theorem UpperTheory.V.Cu.IrrKey.dec (h2 : (2 : K) ≠ 0) (v : Fin 4 → K) : Pm *ᵥ (Qp *ᵥ v) + Mm *ᵥ (Qm *ᵥ v) = v := by sorry
