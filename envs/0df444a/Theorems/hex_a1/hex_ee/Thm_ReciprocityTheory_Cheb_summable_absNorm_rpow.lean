-- Prove2me | Theorems.hex_a1.hex_ee.Thm_ReciprocityTheory_Cheb_summable_absNorm_rpow
-- name    : ReciprocityTheory.Cheb.summable_absNorm_rpow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T03:55:13.628796+00:00
-- url     : https://prove2.me/theorems/a1eedde9-92a9-4ecf-90ee-6a64522fc0f7
-- title:
--   Cheb: summable abs Norm rpow
-- statement:
--   The Cheb construction uses the summable abs Norm rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/EulerSum.lean#L106-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/EulerSum.lean#L106-L108

import Definitions.hex_ad.hex_26.Def_ReciprocityTheory_Chebotarev_NZIdeal
import Definitions.hex_b7.hex_d8.Def_ReciprocityTheory_Chebotarev_EulerSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Filter Topology
open ReciprocityTheory ReciprocityTheory.Cheb

theorem ReciprocityTheory.Cheb.summable_absNorm_rpow (E : Type) [Field E] [NumberField E] {s : ℝ} (hs : 1 < s) :
    Summable (fun a : NZIdeal E => ((Ideal.absNorm a.1 : ℕ) : ℝ) ^ (-s)) := by sorry
