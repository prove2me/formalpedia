-- Prove2me | Theorems.hex_c0.hex_91.Thm_GroundTheory_PAdicHodge_PhiGamma_toWC_coeff
-- name    : GroundTheory.PAdicHodge.PhiGamma.toWC_coeff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:19:22.978896+00:00
-- url     : https://prove2.me/theorems/c091f83f-4bab-546b-a4c4-4e1bec14a4a5
-- title:
--   Phi Gamma: to WC coeff
-- statement:
--   The Phi Gamma construction uses the to WC coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PhiGammaBase.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/PhiGammaBase.lean#L29-L31

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_40.hex_f7.Def_GroundTheory_PAdicHodge_TiltAlgebra
import Definitions.hex_fd.hex_39.Def_GroundTheory_PAdicHodge_TateCpTwist
import Definitions.hex_cd.hex_c4.Def_GroundTheory_PAdicHodge_PhiGammaBase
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
open WittVector
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.PhiGamma
variable (p : ℕ) [hp : Fact p.Prime]

theorem GroundTheory.PAdicHodge.PhiGamma.toWC_coeff (x : AInf ℂ_[p] p) (n : ℕ) :
    (toWC p x).coeff n = algebraMap (Ob p) (Cb p) (x.coeff n) := by sorry
