-- Prove2me | Theorems.hex_84.hex_ed.Thm_LateralTheory_KummerTheory_ValAICPf_mem_of_root
-- name    : LateralTheory.KummerTheory.ValAICPf.mem_of_root
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:28:12.731272+00:00
-- url     : https://prove2.me/theorems/84ed270a-d999-4d31-b63e-e7a23125bcca
-- title:
--   Val AICPf: mem of root
-- statement:
--   The Val AICPf construction uses the mem of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean#L10-L13

import Definitions.hex_8a.hex_73.Def_Development_EtaleCohomology_KummerTheory_PlacePf
import Definitions.hex_95.hex_cf.Def_Development_EtaleCohomology_KummerTheory_PlacePfVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ValAICPf
variable {K : Type} [Field K] [IsAlgClosed K] (T : ValuationSubring K)

theorem LateralTheory.KummerTheory.ValAICPf.mem_of_root (p : T[X]) (hp : p.Monic) (r : K) (hr : (p.map (algebraMap T K)).eval r = 0) : r ∈ T := by sorry
