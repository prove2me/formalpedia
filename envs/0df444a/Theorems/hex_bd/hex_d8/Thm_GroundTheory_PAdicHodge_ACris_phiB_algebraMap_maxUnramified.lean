-- Prove2me | Theorems.hex_bd.hex_d8.Thm_GroundTheory_PAdicHodge_ACris_phiB_algebraMap_maxUnramified
-- name    : GroundTheory.PAdicHodge.ACris.phiB_algebraMap_maxUnramified
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T23:57:03.802019+00:00
-- url     : https://prove2.me/theorems/bdd89efa-df3b-5325-8adf-e6815dd8ab63
-- title:
--   ACris: phi B algebra Map max Unramified
-- statement:
--   The ACris construction uses the phi B algebra Map max Unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L88-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/UnramifiedFrob.lean#L88-L100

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

theorem GroundTheory.PAdicHodge.ACris.phiB_algebraMap_maxUnramified {ε : PreTilt (normInteger ℂ_[p]) p}
    (hε : PreTilt.untilt ε = 1) (k : K₀) :
    phiB hε (algebraMap K₀ (BCris hε) k) = algebraMap K₀ (BCris hε) (maxUnramifiedFrobenius K k) := by sorry
