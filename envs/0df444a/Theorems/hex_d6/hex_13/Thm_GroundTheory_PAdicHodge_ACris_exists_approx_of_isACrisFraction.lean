-- Prove2me | Theorems.hex_d6.hex_13.Thm_GroundTheory_PAdicHodge_ACris_exists_approx_of_isACrisFraction
-- name    : GroundTheory.PAdicHodge.ACris.exists_approx_of_isACrisFraction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:00.862979+00:00
-- url     : https://prove2.me/theorems/d613e217-373b-5078-a898-b9f076996832
-- title:
--   ACris: exists approx of is ACris Fraction
-- statement:
--   The ACris construction uses the exists approx of is ACris Fraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L130-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L130-L185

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

theorem GroundTheory.PAdicHodge.ACris.exists_approx_of_isACrisFraction (m : ℕ) :
    ∀ y : PadicAlgCl p, IsACrisFraction y → ‖y‖ ≤ 1 →
      ∃ u ∈ unramifiedClosure p, ‖y - u‖ ≤ ‖(p : PadicAlgCl p)‖ ^ m := by sorry
