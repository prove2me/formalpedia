-- Prove2me | Theorems.hex_88.hex_18.Thm_UpperTheory_V_ZK_hbd_cone
-- name    : UpperTheory.V.ZK.hbd_cone
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:37.38527+00:00
-- url     : https://prove2.me/theorems/88186667-5e19-5445-b195-879e3f426012
-- title:
--   ZK: hbd cone
-- statement:
--   The ZK construction uses the hbd cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L36-L49

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_8e.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ToInhPartialProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable (A : Type) [CommRing A] {G : Type}

theorem UpperTheory.V.ZK.hbd_cone (a : G) (n : ℕ) (y : Ch A G (n + 1)) :
    hbd A G (n + 1) (cone A a (n + 1) y) = y - cone A a n (hbd A G n y) := by sorry
