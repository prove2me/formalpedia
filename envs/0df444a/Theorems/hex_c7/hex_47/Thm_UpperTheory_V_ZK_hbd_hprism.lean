-- Prove2me | Theorems.hex_c7.hex_47.Thm_UpperTheory_V_ZK_hbd_hprism
-- name    : UpperTheory.V.ZK.hbd_hprism
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:30:42.518941+00:00
-- url     : https://prove2.me/theorems/c747480c-e045-52df-9fd7-14e45195cc60
-- title:
--   ZK: hbd hprism
-- statement:
--   The ZK construction uses the hbd hprism property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L107-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L107-L129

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

theorem UpperTheory.V.ZK.hbd_hprism (f : G → G) (n : ℕ) (y : Ch A G (n + 1)) :
    hbd A G (n + 1) (hprism A f (n + 1) y) + hprism A f n (hbd A G n y) = hmap A f (n + 1) y - y := by sorry
