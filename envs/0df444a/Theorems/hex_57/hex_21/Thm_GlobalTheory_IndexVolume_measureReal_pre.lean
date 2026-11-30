-- Prove2me | Theorems.hex_57.hex_21.Thm_GlobalTheory_IndexVolume_measureReal_pre
-- name    : GlobalTheory.IndexVolume.measureReal_pre
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:45:38.000272+00:00
-- url     : https://prove2.me/theorems/57214f03-452a-5e0d-b683-d4a6a7a62028
-- title:
--   Index Volume: measure Real pre
-- statement:
--   The Index Volume construction uses the measure Real pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L222-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L222-L226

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

theorem GlobalTheory.IndexVolume.measureReal_pre (hν : ν (𝒪[F] : Set F) = 1) {m n : Type} [Fintype m] [Fintype n]
    (S : Set (Matrix m n 𝓀[F])) :
    (volAdd ν m n).real (pre S) = Nat.card S / resCard F ^ (Fintype.card m * Fintype.card n) := by sorry
