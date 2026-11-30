-- Prove2me | Theorems.hex_7b.hex_38.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_gMat_univ
-- name    : PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.gMat_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:51:57.997384+00:00
-- url     : https://prove2.me/theorems/7b38cd69-66b9-54b2-9ecd-4421bcc87550
-- title:
--   Minuscule Central Eigen: g Mat univ
-- statement:
--   The Minuscule Central Eigen construction uses the g Mat univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/MinusculeCentralEigen.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaBound/MinusculeCentralEigen.lean#L29-L31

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

theorem PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.gMat_univ (c : Pairs (Finset.univ : Finset (Fin n)) → 𝓀[F]) :
    gMat (F := F) Finset.univ c = torusPow F n (fun _ => 1) := by sorry
