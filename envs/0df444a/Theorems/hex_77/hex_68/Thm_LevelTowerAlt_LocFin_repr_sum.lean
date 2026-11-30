-- Prove2me | Theorems.hex_77.hex_68.Thm_LevelTowerAlt_LocFin_repr_sum
-- name    : LevelTowerAlt.LocFin.repr_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:33:39.373847+00:00
-- url     : https://prove2.me/theorems/77688616-31fa-4a05-b61e-88157e0cbfc4
-- title:
--   Loc Fin: repr sum
-- statement:
--   The Loc Fin construction uses the repr sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/FiniteSat.lean#L13-L16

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

theorem LevelTowerAlt.LocFin.repr_sum (e : Module.Basis (Fin N) ℤ Λ) (v : Fin m → Λ) (y : Fin m → ℤ) :
    (fun k => e.repr (∑ i, y i • v i) k) = (coords e v)ᵀ *ᵥ y := by sorry
