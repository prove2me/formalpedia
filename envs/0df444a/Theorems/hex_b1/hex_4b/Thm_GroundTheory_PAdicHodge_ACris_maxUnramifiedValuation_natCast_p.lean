-- Prove2me | Theorems.hex_b1.hex_4b.Thm_GroundTheory_PAdicHodge_ACris_maxUnramifiedValuation_natCast_p
-- name    : GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_natCast_p
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T23:56:54.199741+00:00
-- url     : https://prove2.me/theorems/b14beea2-f2e4-5756-8e98-c2b9eeefb0f0
-- title:
--   ACris: max Unramified Valuation nat Cast p
-- statement:
--   The ACris construction uses the max Unramified Valuation nat Cast p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L190-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L190-L193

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

theorem GroundTheory.PAdicHodge.ACris.maxUnramifiedValuation_natCast_p : maxUnramifiedValuation K (p : K₀) = 1 := by sorry
