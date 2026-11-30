-- Prove2me | Theorems.hex_56.hex_70.Thm_UnitaryFrameBall_Tr_gram_eq
-- name    : UnitaryFrameBall.Tr.gram_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:28:08.953133+00:00
-- url     : https://prove2.me/theorems/56709c0a-6169-5c69-a07e-487af419bc9f
-- title:
--   Tr: gram eq
-- statement:
--   The Tr construction uses the gram eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/Imports.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/ArcCellEmbeddings/Imports.lean#L19-L23

import Mathlib
import Definitions.hex_2b.hex_2c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ZeroMemLieBall
import Definitions.hex_6c.hex_80.Def_Development_WeilBound_CoreStatements_ArcCellEmbeddings_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol GlobalTheory.CompanionTheory.Ar.abelian₂
open scoped ENNReal NNReal Pointwise
noncomputable section
open UnitaryFrameBall UnitaryFrameBall.Tr
variable {ι : Type} {r : ℕ}

theorem UnitaryFrameBall.Tr.gram_eq [Fintype ι] {H : ι → Matrix (Fin r) (Fin r) ℂ} {n : ℕ} (b : Module.Basis (Fin n) ℝ (suLie H)) :
    (Matrix.of fun k l => trForm (b k).1 (b l).1) = LinearMap.BilinForm.toMatrix b (trB H) := by sorry
