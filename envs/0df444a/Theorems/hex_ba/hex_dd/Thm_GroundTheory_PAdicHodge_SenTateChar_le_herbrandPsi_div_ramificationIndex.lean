-- Prove2me | Theorems.hex_ba.hex_dd.Thm_GroundTheory_PAdicHodge_SenTateChar_le_herbrandPsi_div_ramificationIndex
-- name    : GroundTheory.PAdicHodge.SenTateChar.le_herbrandPsi_div_ramificationIndex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:37:48.64193+00:00
-- url     : https://prove2.me/theorems/badd16c8-12c6-5bf8-9ce0-6df755d3b13a
-- title:
--   Sen Tate Char: le herbrand Psi div ramification Index
-- statement:
--   The Sen Tate Char construction uses the le herbrand Psi div ramification Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L258-L336
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SenTateCharLevels.lean#L258-L336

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

theorem GroundTheory.PAdicHodge.SenTateChar.le_herbrandPsi_div_ramificationIndex (hη : Continuous η) (hA : ∀ n, artinImage K η n ≠ ⊥)
    {n' n₀ e : ℕ} (hn' : n' ≤ n₀) (h2 : 2 ≤ artinLevel K η n')
    (hper : ∀ n, n₀ ≤ n → artinLevel K η (n + e) = artinLevel K η n + 1)
    {k N : ℕ} (hNk : artinLevel K η N ≤ k) (hN1 : k + 1 ≤ artinLevel K η (N + 1))
    (hNq : n₀ + e * (k - artinLevel K η n₀) ≤ N)
    [FiniteDimensional K (charTower η (k + 1))] [IsAbelianGalois K (charTower η (k + 1))] :
    (e : ℝ) / p * ∑ i ∈ Finset.range (k - artinLevel K η n₀), (p : ℝ) ^ (-(i : ℤ)) ≤
      herbrandPsi K (charTower η (k + 1)) N / ramificationIndex K (charTower η (k + 1)) := by sorry
