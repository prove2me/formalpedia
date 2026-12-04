-- Prove2me | Theorems.hex_c9.hex_72.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_last_artinLevel_le
-- name    : GroundTheory.PAdicHodge.SenTateChar.exists_last_artinLevel_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:40.964824+00:00
-- url     : https://prove2.me/theorems/c972a312-fbe7-53d3-b61d-b21b891f664a
-- title:
--   Sen Tate Char: exists last artin Level le
-- statement:
--   The Sen Tate Char construction uses the exists last artin Level le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L232-L256
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L232-L256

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

theorem GroundTheory.PAdicHodge.SenTateChar.exists_last_artinLevel_le (hA : ∀ n, artinImage K η n ≠ ⊥) {n₀ e : ℕ}
    (hper : ∀ n, n₀ ≤ n → artinLevel K η (n + e) = artinLevel K η n + 1) {k : ℕ}
    (hk : artinLevel K η n₀ ≤ k) :
    ∃ N, artinLevel K η N ≤ k ∧ k + 1 ≤ artinLevel K η (N + 1) ∧
      n₀ + e * (k - artinLevel K η n₀) ≤ N := by sorry
