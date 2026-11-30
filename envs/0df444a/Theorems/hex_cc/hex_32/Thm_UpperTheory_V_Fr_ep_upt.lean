-- Prove2me | Theorems.hex_cc.hex_32.Thm_UpperTheory_V_Fr_ep_upt
-- name    : UpperTheory.V.Fr.ep_upt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:18:00.068131+00:00
-- url     : https://prove2.me/theorems/cc32068a-ce37-56f1-ac16-50f7536e6595
-- title:
--   Fr: ep upt
-- statement:
--   The Fr construction uses the ep upt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EpUpt.lean#L5-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/FrobeniusSmoothVectors/EpUpt.lean#L5-L41

import Definitions.hex_57.hex_13.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpresGr
import Definitions.hex_3a.hex_68.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_EpUpt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr

theorem UpperTheory.V.Fr.ep_upt :
    ∀ {C : Type} [CommRing C] {n : ℕ} (h T T' : Matrix (Fin n) (Fin n) C), UpT T → UpT T' → (∀ i j, j < i → IsUnit (T j j - T' i i)) → h * T = T' * h → UpT h := by sorry
