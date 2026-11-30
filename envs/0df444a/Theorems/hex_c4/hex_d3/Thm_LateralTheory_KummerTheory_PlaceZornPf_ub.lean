-- Prove2me | Theorems.hex_c4.hex_d3.Thm_LateralTheory_KummerTheory_PlaceZornPf_ub
-- name    : LateralTheory.KummerTheory.PlaceZornPf.ub
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:19.383349+00:00
-- url     : https://prove2.me/theorems/c4d379cf-01aa-5e4c-a35d-d6ce858d4267
-- title:
--   Place Zorn Pf: ub
-- statement:
--   The Place Zorn Pf construction uses the ub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceExPfZorn.lean#L14-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlaceExPfZorn.lean#L14-L55

import Definitions.hex_16.hex_f6.Def_Development_EtaleCohomology_KummerTheory_PlaceExPf
import Definitions.hex_c9.hex_ae.Def_Development_EtaleCohomology_KummerTheory_PlaceExPfZorn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.PlaceZornPf
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem LateralTheory.KummerTheory.PlaceZornPf.ub (s : Set (LocalSubring K)) (hs : s ⊆ {A | PlaceGood k K A}) (H : IsChain (· ≤ ·) s)
    (y : LocalSubring K) (hys : y ∈ s) :
    ∃ U ∈ {A | PlaceGood k K A}, ∀ z ∈ s, z ≤ U := by sorry
