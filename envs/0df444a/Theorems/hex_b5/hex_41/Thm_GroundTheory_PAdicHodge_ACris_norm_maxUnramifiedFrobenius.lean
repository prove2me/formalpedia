-- Prove2me | Theorems.hex_b5.hex_41.Thm_GroundTheory_PAdicHodge_ACris_norm_maxUnramifiedFrobenius
-- name    : GroundTheory.PAdicHodge.ACris.norm_maxUnramifiedFrobenius
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T23:57:11.310835+00:00
-- url     : https://prove2.me/theorems/b541531f-0fc2-5318-b35f-508e4b7228a6
-- title:
--   ACris: norm max Unramified Frobenius
-- statement:
--   The ACris construction uses the norm max Unramified Frobenius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L201-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L201-L209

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
variable [FiniteDimensional ℚ_[p] K]

theorem GroundTheory.PAdicHodge.ACris.norm_maxUnramifiedFrobenius (x : K₀) : ‖((maxUnramifiedFrobenius K x : K₀) : PadicAlgCl p)‖ = ‖(x : PadicAlgCl p)‖ := by sorry
