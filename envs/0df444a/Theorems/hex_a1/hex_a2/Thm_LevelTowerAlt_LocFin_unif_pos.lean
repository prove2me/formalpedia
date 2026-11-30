-- Prove2me | Theorems.hex_a1.hex_a2.Thm_LevelTowerAlt_LocFin_unif_pos
-- name    : LevelTowerAlt.LocFin.unif_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:53.439049+00:00
-- url     : https://prove2.me/theorems/a1a2c2fd-637f-5372-966d-bd8277d18b75
-- title:
--   Loc Fin: unif pos
-- statement:
--   The Loc Fin construction uses the unif pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L107-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L107-L131

import Mathlib
import Definitions.hex_87.hex_0a.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_UniLatA
import Definitions.hex_92.hex_27.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteSat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open LevelTowerAlt LevelTowerAlt.LocFin
variable {Λ : Type} [AddCommGroup Λ] {N m : ℕ}

theorem LevelTowerAlt.LocFin.unif_pos (S0 : Matrix (Fin N) (Fin N) ℝ) (h0 : ∀ x : Fin N → ℝ, x ≠ 0 → 0 < x ⬝ᵥ S0 *ᵥ x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ S in 𝓝 S0, ∀ x : Fin N → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ S *ᵥ x := by sorry
