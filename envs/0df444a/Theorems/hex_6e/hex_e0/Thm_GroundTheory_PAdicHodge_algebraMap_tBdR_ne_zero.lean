-- Prove2me | Theorems.hex_6e.hex_e0.Thm_GroundTheory_PAdicHodge_algebraMap_tBdR_ne_zero
-- name    : GroundTheory.PAdicHodge.algebraMap_tBdR_ne_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:49:47.122269+00:00
-- url     : https://prove2.me/theorems/6ee05f4c-6a7b-51ea-b3ff-4000eda485e0
-- title:
--   PAdic Hodge: algebra Map t Bd R ne zero
-- statement:
--   The PAdic Hodge construction uses the algebra Map t Bd R ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ThetaBDeRhamPlusFieldCycloUnitBdRZpow.lean#L24-L25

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

theorem GroundTheory.PAdicHodge.algebraMap_tBdR_ne_zero : algebraMap 𝔹 𝔹dR (tBdR p) ≠ 0 := by sorry
