-- Prove2me | Theorems.hex_b2.hex_9f.Thm_GroundTheory_PAdicHodge_coe_cycloUnitBdR
-- name    : GroundTheory.PAdicHodge.coe_cycloUnitBdR
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:18:47.836242+00:00
-- url     : https://prove2.me/theorems/b29f327f-b072-5583-a374-993ddbd60d19
-- title:
--   PAdic Hodge: coe cyclo Unit Bd R
-- statement:
--   The PAdic Hodge construction uses the coe cyclo Unit Bd R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L43-L44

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

theorem GroundTheory.PAdicHodge.coe_cycloUnitBdR (σ : Gal(PadicAlgCl p/L)) :
    (cycloUnitBdR σ : 𝔹) = algebraMap ℚ_[p] 𝔹 ((cycloChar L σ : ℤ_[p]) : ℚ_[p]) := by sorry
