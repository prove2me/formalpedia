-- Prove2me | Theorems.hex_d1.hex_ee.Thm_GlobalTheory_IndexVolume_index_mul_volGroup
-- name    : GlobalTheory.IndexVolume.index_mul_volGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:08:38.08014+00:00
-- url     : https://prove2.me/theorems/d1ee2b02-810f-5761-8183-ab89b3c31d62
-- title:
--   Index Volume: index mul vol Group
-- statement:
--   The Index Volume construction uses the index mul vol Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L233-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L233-L241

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

theorem GlobalTheory.IndexVolume.index_mul_volGroup (hν : ν (𝒪[F] : Set F) = 1) {n : Type} [Fintype n] [DecidableEq n]
    {H : Subgroup (GL n 𝒪[F])} (hH : princ 𝒪[F] n ≤ H) :
    (H.index : ℝ) * volGroup ν H = qE (resCard F) 1 (Fintype.card n) := by sorry
