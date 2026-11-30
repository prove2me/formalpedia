-- Prove2me | Theorems.hex_a1.hex_34.Thm_GlobalTheory_IndexVolume_measurableSet_pre_singleton
-- name    : GlobalTheory.IndexVolume.measurableSet_pre_singleton
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:45:40.313049+00:00
-- url     : https://prove2.me/theorems/a134fa99-4116-52e8-ab59-746ccd004ffa
-- title:
--   Index Volume: measurable Set pre singleton
-- statement:
--   The Index Volume construction uses the measurable Set pre singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L184-L187

import Mathlib
import Definitions.hex_bf.hex_0b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_GLVolumeIndex
import Definitions.hex_bb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableSetPreSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexVolume
open MeasureTheory Matrix Finset ValuativeRel
open Formalism.MainNotions.ZetaProductPairs (qE zetaProd idxPar Lpair)
open GlobalTheory.IndefiniteRowSideFullHecke.GLVolumeIndex
open scoped Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F] (ν : Measure F) [ν.IsAddHaarMeasure]
omit [ν.IsAddHaarMeasure]

theorem GlobalTheory.IndexVolume.measurableSet_pre_singleton {m n : Type} [Fintype m] [Fintype n] (B : Matrix m n 𝓀[F]) :
    MeasurableSet (pre {B}) := by sorry
