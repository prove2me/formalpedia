-- Prove2me | Theorems.hex_da.hex_74.Thm_LevelTowerAlt_LocalPrimeBound_exists_prime_mem
-- name    : LevelTowerAlt.LocalPrimeBound.exists_prime_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:10:55.352821+00:00
-- url     : https://prove2.me/theorems/da74f6c9-c1bd-5e75-b3da-9c72f91dc50d
-- title:
--   Local Prime Bound: exists prime mem
-- statement:
--   The Local Prime Bound construction uses the exists prime mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/InFibreLoc.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/InFibreLoc.lean#L14-L24

import Mathlib
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
import Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
import Definitions.hex_f1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionFieldStatement
import Definitions.hex_05.hex_b3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_InFibreLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound

theorem LevelTowerAlt.LocalPrimeBound.exists_prime_mem {O : Type} [CommRing O] (P : Ideal O) [hP : P.IsPrime] (n : ℕ) (hn : n ≠ 0)
    (h : (n : O) ∈ P) : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ (r : O) ∈ P := by sorry
