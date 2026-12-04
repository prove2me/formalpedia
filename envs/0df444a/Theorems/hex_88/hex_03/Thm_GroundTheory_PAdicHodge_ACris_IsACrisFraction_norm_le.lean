-- Prove2me | Theorems.hex_88.hex_03.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_norm_le
-- name    : GroundTheory.PAdicHodge.ACris.IsACrisFraction.norm_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:05.669619+00:00
-- url     : https://prove2.me/theorems/8803e9ac-6b0f-51a2-93d1-345e3820038b
-- title:
--   Is ACris Fraction: norm le
-- statement:
--   The Is ACris Fraction construction uses the norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L83-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L83-L98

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

theorem GroundTheory.PAdicHodge.ACris.IsACrisFraction.norm_le {y : PadicAlgCl p} (hy : IsACrisFraction y) (h1 : ‖y‖ < 1) :
    ‖y‖ ≤ ‖(p : PadicAlgCl p)‖ := by sorry
