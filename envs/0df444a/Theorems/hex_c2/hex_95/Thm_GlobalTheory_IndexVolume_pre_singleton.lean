-- Prove2me | Theorems.hex_c2.hex_95.Thm_GlobalTheory_IndexVolume_pre_singleton
-- name    : GlobalTheory.IndexVolume.pre_singleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:45:49.883042+00:00
-- url     : https://prove2.me/theorems/c295cce2-5592-5bbe-ae54-4d7cde01c70e
-- title:
--   Index Volume: pre singleton
-- statement:
--   The Index Volume construction uses the pre singleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L142-L150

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

theorem GlobalTheory.IndexVolume.pre_singleton {m n : Type} (B : Matrix m n 𝓀[F]) :
    pre {B} = Set.univ.pi fun i => Set.univ.pi fun j => cell (B i j) := by sorry
