-- Prove2me | Theorems.hex_a4.hex_2d.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_torusPow_one_mem
-- name    : PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.torusPow_one_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:51:57.705474+00:00
-- url     : https://prove2.me/theorems/a42d6e5d-0cae-5022-94c0-c633e29b7cc2
-- title:
--   Minuscule Central Eigen: torus Pow one mem
-- statement:
--   The Minuscule Central Eigen construction uses the torus Pow one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/MinusculeCentralEigen.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/MinusculeCentralEigen.lean#L33-L36

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.torusPow_one_mem : torusPow F n (fun _ => 1) ∈ minusculeSet F n n := by sorry
