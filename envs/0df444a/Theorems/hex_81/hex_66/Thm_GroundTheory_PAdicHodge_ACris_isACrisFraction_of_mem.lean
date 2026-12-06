-- Prove2me | Theorems.hex_81.hex_66.Thm_GroundTheory_PAdicHodge_ACris_isACrisFraction_of_mem
-- name    : GroundTheory.PAdicHodge.ACris.isACrisFraction_of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T14:47:00.096154+00:00
-- url     : https://prove2.me/theorems/81669689-4968-519e-9fb7-38e8f5c0b1aa
-- title:
--   ACris: is ACris Fraction of mem
-- statement:
--   The ACris construction uses the is ACris Fraction of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L66-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisNewtonFrac.lean#L66-L76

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

theorem GroundTheory.PAdicHodge.ACris.isACrisFraction_of_mem {u : PadicAlgCl p} (hu : u ∈ unramifiedClosure p) :
    IsACrisFraction u := by sorry
