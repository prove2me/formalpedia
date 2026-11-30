-- Prove2me | Theorems.hex_a1.hex_fe.Thm_GlobalTheory_ReindexTorus_map_reindexGL_KO
-- name    : GlobalTheory.ReindexTorus.map_reindexGL_KO
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:58:50.594313+00:00
-- url     : https://prove2.me/theorems/a1fe4d99-11a2-4944-a65c-754f90b3e1fa
-- title:
--   Reindex Torus: map reindex GL KO
-- statement:
--   The Reindex Torus construction uses the map reindex GL KO property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjUniformizerPowerDiagonalGLReindex.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RelIndexConjUniformizerPowerDiagonalGLReindex.lean#L17-L25

import Definitions.hex_2b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BorelParam
import Definitions.hex_0e.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelIndexConjUniformizerPowerDiagonalGLReindex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound
noncomputable section
open GlobalTheory GlobalTheory.ReindexTorus
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem GlobalTheory.ReindexTorus.map_reindexGL_KO (σ : n ≃ n') : (KO k n).map (reindexGL k σ).toMonoidHom = KO k n' := by sorry
