-- Prove2me | Theorems.hex_b3.hex_0a.Thm_GroundTheory_PAdicHodge_SenTateChar_upperRamificationGroup_charTower_eq_map
-- name    : GroundTheory.PAdicHodge.SenTateChar.upperRamificationGroup_charTower_eq_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T15:30:59.008023+00:00
-- url     : https://prove2.me/theorems/b30ad3a7-54de-5fdb-aa26-80562bc1a8df
-- title:
--   Sen Tate Char: upper Ramification Group char Tower eq map
-- statement:
--   The Sen Tate Char construction uses the upper Ramification Group char Tower eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L99-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L99-L118

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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

theorem GroundTheory.PAdicHodge.SenTateChar.upperRamificationGroup_charTower_eq_map (hη : Continuous η) {k n : ℕ}
    (hA : artinImage K η n ≠ ⊥) (h2 : 2 ≤ artinLevel K η n)
    [FiniteDimensional K (charTower η k)] [IsAbelianGalois K (charTower η k)] :
    upperRamificationGroup K (charTower η k) n =
      (charTowerGal η (min (artinLevel K η n) k)).map
        (AlgEquiv.restrictNormalHom (charTower η k)) := by sorry
