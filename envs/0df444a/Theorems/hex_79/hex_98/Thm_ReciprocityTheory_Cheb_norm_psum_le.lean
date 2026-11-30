-- Prove2me | Theorems.hex_79.hex_98.Thm_ReciprocityTheory_Cheb_norm_psum_le
-- name    : ReciprocityTheory.Cheb.norm_psum_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:48:27.316574+00:00
-- url     : https://prove2.me/theorems/799889ee-b41c-42f4-82ee-471a16d27e26
-- title:
--   Cheb: norm psum le
-- statement:
--   The Cheb construction uses the norm psum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CycOrth.lean#L57-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/Chebotarev/CycOrth.lean#L57-L62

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

theorem ReciprocityTheory.Cheb.norm_psum_le {l : ℕ} (χ : DirichletCharacter ℂ l) (s : ℝ)
    (hS : Summable (fun q : Prm E => ((Nrm q : ℕ) : ℝ) ^ (-s))) :
    ‖Psum E χ s‖ ≤ PE E s := by sorry
