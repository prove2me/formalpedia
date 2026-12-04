-- Prove2me | Theorems.hex_7e.hex_fc.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_mem_upperRamificationGroup_iff_level
-- name    : GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_mem_upperRamificationGroup_iff_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:54.362328+00:00
-- url     : https://prove2.me/theorems/7efcc092-46c1-5ba5-b4d1-158f5866185c
-- title:
--   Sen Tate Char: restrict Normal Hom mem upper Ramification Group iff level
-- statement:
--   The Sen Tate Char construction uses the restrict Normal Hom mem upper Ramification Group iff level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L91-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L91-L97

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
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
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}

theorem GroundTheory.PAdicHodge.SenTateChar.restrictNormalHom_mem_upperRamificationGroup_iff_level (hη : Continuous η) {k n : ℕ}
    (hA : artinImage K η n ≠ ⊥) (h2 : 2 ≤ artinLevel K η n)
    [FiniteDimensional K (charTower η k)] [IsAbelianGalois K (charTower η k)]
    (σ : Gal(PadicAlgCl p/K)) :
    AlgEquiv.restrictNormalHom (charTower η k) σ ∈ upperRamificationGroup K (charTower η k) n ↔
      η σ ∈ unitsOneAdd p (min (artinLevel K η n) k) := by sorry
