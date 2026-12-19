-- Prove2me | Theorems.hex_7e.hex_46.Thm_GroundTheory_PAdicHodge_ACris_maxUnramifiedValuation_eq_coe_iff
-- name    : GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_eq_coe_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:57:11.274783+00:00
-- url     : https://prove2.me/theorems/7e46d703-2413-5692-9765-31d4688ab91b
-- title:
--   ACris: max Unramified Valuation eq coe iff
-- statement:
--   The ACris construction uses the max Unramified Valuation eq coe iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L178-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L178-L183

import Mathlib
import Definitions.hex_6b.hex_91.Def_GroundTheory_PAdicHodge_BCrisTensorK
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
import Definitions.hex_ee.hex_7f.Def_GroundTheory_PAdicHodge_CyclotomicTower
import Definitions.hex_d5.hex_23.Def_GroundTheory_PAdicHodge_UnramifiedFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
local notation "K₀" => maxUnramified p K
variable {K}

theorem GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_eq_coe_iff {x : K₀} (hx : x ≠ 0) {D : ℤ} :
    maxUnramifiedValuation K x = D ↔ ‖(x : PadicAlgCl p)‖ = ‖(p : PadicAlgCl p)‖ ^ D := by sorry
