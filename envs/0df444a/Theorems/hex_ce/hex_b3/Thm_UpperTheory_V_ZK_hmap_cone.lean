-- Prove2me | Theorems.hex_ce.hex_b3.Thm_UpperTheory_V_ZK_hmap_cone
-- name    : UpperTheory.V.ZK.hmap_cone
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:30:38.550464+00:00
-- url     : https://prove2.me/theorems/ceb3b951-7f00-590e-8810-8754502fb1bf
-- title:
--   ZK: hmap cone
-- statement:
--   The ZK construction uses the hmap cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L63-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ToInhPartialProd.lean#L63-L69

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

theorem UpperTheory.V.ZK.hmap_cone {H : Type} (f : G → H) (a : G) (n : ℕ) (y : Ch A G n) :
    hmap A f (n + 1) (cone A a n y) = cone A (f a) n (hmap A f n y) := by sorry
