-- Prove2me | Theorems.hex_9b.hex_d4.Thm_GroundTheory_PAdicHodge_ACris_phiPlus_gal_smul
-- name    : GroundTheory.PAdicHodge.ACris.phiPlus_gal_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:45:25.010357+00:00
-- url     : https://prove2.me/theorems/9bd4b9f6-36b8-502a-82ad-7cb1479268c5
-- title:
--   ACris: phi Plus gal smul
-- statement:
--   The ACris construction uses the phi Plus gal smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/InstMulSemiringActionGalPlus.lean#L121-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/InstMulSemiringActionGalPlus.lean#L121-L129

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Definitions.hex_46.hex_f8.Def_GroundTheory_PAdicHodge_InstMulSemiringActionGalPlus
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
set_option maxHeartbeats 4000000
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.ACris.phiPlus_gal_smul (σ : Gal(PadicAlgCl p/K)) (x : BCrisPlus ℂ_[p] p) :
    phiPlus ℂ_[p] p (σ • x) = σ • phiPlus ℂ_[p] p x := by sorry
