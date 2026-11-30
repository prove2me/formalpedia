-- Prove2me | Theorems.hex_a8.hex_47.Thm_GroundTheory_PAdicHodge_gal_smul_sub_mem_fil_succ
-- name    : GroundTheory.PAdicHodge.gal_smul_sub_mem_fil_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:18:13.019988+00:00
-- url     : https://prove2.me/theorems/a847804f-1c5d-5448-91c0-a31cdd8e9ef0
-- title:
--   PAdic Hodge: gal smul sub mem fil succ
-- statement:
--   The PAdic Hodge construction uses the gal smul sub mem fil succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L90-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L90-L94

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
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
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

theorem GroundTheory.PAdicHodge.gal_smul_sub_mem_fil_succ (σ : Gal(PadicAlgCl p/L)) {i : ℤ} {x y : 𝔹dR}
    (h : x - y ∈ IsPerfectoidField.fil ℂ_[p] p (i + 1)) :
    σ • x - σ • y ∈ IsPerfectoidField.fil ℂ_[p] p (i + 1) := by sorry
