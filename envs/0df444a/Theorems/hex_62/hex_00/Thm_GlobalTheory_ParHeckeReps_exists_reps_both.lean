-- Prove2me | Theorems.hex_62.hex_00.Thm_GlobalTheory_ParHeckeReps_exists_reps_both
-- name    : GlobalTheory.ParHeckeReps.exists_reps_both
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:14:59.402762+00:00
-- url     : https://prove2.me/theorems/6200614b-8599-54c2-95f8-e1df2fe05ca8
-- title:
--   Par Hecke Reps: exists reps both
-- statement:
--   The Par Hecke Reps construction uses the exists reps both property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsParahoricAndIntegralGLDoubleCosetReps.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsParahoricAndIntegralGLDoubleCosetReps.lean#L11-L14

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_b7.hex_62.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCompactParahoric
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_b1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsParahoricAndIntegralGLDoubleCosetReps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection
  GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
open GlobalTheory GlobalTheory.ParHeckeReps

theorem GlobalTheory.ParHeckeReps.exists_reps_both : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (A D : Type) [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D],
    (∀ g : GL (A ⊕ D) k, ∃ R d, IsReps g R d) ∧ ∀ g : GL D k, ∃ R, IsRepsK g R := by sorry
