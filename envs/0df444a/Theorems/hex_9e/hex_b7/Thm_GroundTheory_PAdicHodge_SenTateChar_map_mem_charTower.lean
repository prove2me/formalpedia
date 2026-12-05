-- Prove2me | Theorems.hex_9e.hex_b7.Thm_GroundTheory_PAdicHodge_SenTateChar_map_mem_charTower
-- name    : GroundTheory.PAdicHodge.SenTateChar.map_mem_charTower
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:20:44.24522+00:00
-- url     : https://prove2.me/theorems/9eb775d5-6a98-5f92-8377-0a5a8e283472
-- title:
--   Sen Tate Char: map mem char Tower
-- statement:
--   The Sen Tate Char construction uses the map mem char Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L83-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharTower.lean#L83-L89

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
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
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
variable {η}
variable (η)
variable {η}

theorem GroundTheory.PAdicHodge.SenTateChar.map_mem_charTower (hη : Continuous η) {k : ℕ} (σ : Gal(PadicAlgCl p/K)) {y : PadicAlgCl p}
    (hy : y ∈ charTower η k) : σ y ∈ charTower η k := by sorry
