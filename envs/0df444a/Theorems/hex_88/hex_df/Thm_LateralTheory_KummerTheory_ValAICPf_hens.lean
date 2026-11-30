-- Prove2me | Theorems.hex_88.hex_df.Thm_LateralTheory_KummerTheory_ValAICPf_hens
-- name    : LateralTheory.KummerTheory.ValAICPf.hens
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:28:06.339107+00:00
-- url     : https://prove2.me/theorems/88df0859-4dab-51fb-96eb-432afdacae2a
-- title:
--   Val AICPf: hens
-- statement:
--   The Val AICPf construction uses the hens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean#L39-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/PlacePfVal.lean#L39-L63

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

theorem LateralTheory.KummerTheory.ValAICPf.hens : HenselianLocalRing T := by sorry
