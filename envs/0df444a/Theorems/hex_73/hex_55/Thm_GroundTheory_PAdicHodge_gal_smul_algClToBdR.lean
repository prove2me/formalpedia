-- Prove2me | Theorems.hex_73.hex_55.Thm_GroundTheory_PAdicHodge_gal_smul_algClToBdR
-- name    : GroundTheory.PAdicHodge.gal_smul_algClToBdR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:20:26.103195+00:00
-- url     : https://prove2.me/theorems/7355fc7f-1a97-53cc-904d-fd5bc18d9153
-- title:
--   PAdic Hodge: gal smul alg Cl To Bd R
-- statement:
--   The PAdic Hodge construction uses the gal smul alg Cl To Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BdRAlgCl.lean#L160-L180

import Mathlib
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_3a.hex_41.Def_GroundTheory_PAdicHodge_BdRGalois
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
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
open IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p

theorem GroundTheory.PAdicHodge.gal_smul_algClToBdR (σ : Gal(PadicAlgCl p/K)) (x : PadicAlgCl p) :
    σ • algClToBdR p x = algClToBdR p (σ x) := by sorry
