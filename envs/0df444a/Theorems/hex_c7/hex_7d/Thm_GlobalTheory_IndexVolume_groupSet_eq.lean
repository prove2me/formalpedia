-- Prove2me | Theorems.hex_c7.hex_7d.Thm_GlobalTheory_IndexVolume_groupSet_eq
-- name    : GlobalTheory.IndexVolume.groupSet_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:07:15.777605+00:00
-- url     : https://prove2.me/theorems/c77d0f74-4227-51e9-8970-a290aa8d56fa
-- title:
--   Index Volume: group Set eq
-- statement:
--   The Index Volume construction uses the group Set eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L152-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurableSetPreSingleton.lean#L152-L160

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

theorem GlobalTheory.IndexVolume.groupSet_eq {n : Type} [Fintype n] [DecidableEq n] {H : Subgroup (GL n 𝒪[F])}
    (hH : princ 𝒪[F] n ≤ H) : groupSet H = pre (bar H) := by sorry
