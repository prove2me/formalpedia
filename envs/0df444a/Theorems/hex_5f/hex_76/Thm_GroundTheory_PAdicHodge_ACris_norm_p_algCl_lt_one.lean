-- Prove2me | Theorems.hex_5f.hex_76.Thm_GroundTheory_PAdicHodge_ACris_norm_p_algCl_lt_one
-- name    : GroundTheory.PAdicHodge.ACris.norm_p_algCl_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:00.282774+00:00
-- url     : https://prove2.me/theorems/5f76857a-61bd-531f-bc63-8a5bea3715ce
-- title:
--   ACris: norm p alg Cl lt one
-- statement:
--   The ACris construction uses the norm p alg Cl lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L127-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L127-L128

import Mathlib
import Definitions.hex_30.hex_74.Def_GroundTheory_PAdicHodge_BCrisNewtonKey
import Definitions.hex_55.hex_8c.Def_GroundTheory_PAdicHodge_BCrisNewtonFrac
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
open _root_.WittVector Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.ACris.norm_p_algCl_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by sorry
