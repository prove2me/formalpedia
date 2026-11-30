-- Prove2me | Theorems.hex_6a.hex_08.Thm_ReciprocityTheory_Cheb_cyor_cast_rpow
-- name    : ReciprocityTheory.Cheb.cyor_cast_rpow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:21:55.039209+00:00
-- url     : https://prove2.me/theorems/6a08cac9-6e50-4e82-afa8-9244c2c2c639
-- title:
--   Cheb: cyor cast rpow
-- statement:
--   The Cheb construction uses the cyor cast rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CycOrth.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CycOrth.lean#L19-L22

import Definitions.hex_ad.hex_26.Def_ReciprocityTheory_Chebotarev_NZIdeal
import Definitions.hex_8a.hex_60.Def_ReciprocityTheory_Chebotarev_CycOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open ReciprocityTheory ReciprocityTheory.Cheb
variable {E : Type} [Field E] [NumberField E]

theorem ReciprocityTheory.Cheb.cyor_cast_rpow (q : Prm E) (s : ℝ) :
    ((((Nrm q : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) = ((Nrm q : ℕ) : ℂ) ^ (-(s : ℂ)) := by sorry
