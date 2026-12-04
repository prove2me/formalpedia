-- Prove2me | Theorems.hex_6b.hex_c8.Thm_GroundTheory_PAdicHodge_ACris_exists_norm_eq_zpow_of_iota_eq
-- name    : GroundTheory.PAdicHodge.ACris.exists_norm_eq_zpow_of_iota_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:31:13.44249+00:00
-- url     : https://prove2.me/theorems/6bc8346d-0bcd-54ad-b651-96f4e5ea9382
-- title:
--   ACris: exists norm eq zpow of iota eq
-- statement:
--   The ACris construction uses the exists norm eq zpow of iota eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonKey.lean#L20-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonKey.lean#L20-L198

import Mathlib
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
set_option maxHeartbeats 4000000

theorem GroundTheory.PAdicHodge.ACris.exists_norm_eq_zpow_of_iota_eq {y : PadicAlgCl p} (hy : y ≠ 0) {a b : ACris ℂ_[p] p}
    (hb : b ≠ 0) (h : iota ℂ_[p] p a = algClToBdR p y * iota ℂ_[p] p b) :
    ∃ D : ℤ, ‖y‖ = ‖(p : PadicAlgCl p)‖ ^ D := by sorry
