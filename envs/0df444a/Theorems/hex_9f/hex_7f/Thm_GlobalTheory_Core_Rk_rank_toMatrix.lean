-- Prove2me | Theorems.hex_9f.hex_7f.Thm_GlobalTheory_Core_Rk_rank_toMatrix
-- name    : GlobalTheory.Core.Rk.rank_toMatrix
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T18:34:01.871087+00:00
-- url     : https://prove2.me/theorems/9f7f9635-ef57-4017-905e-83e45190f4d1
-- title:
--   Rk: rank to Matrix
-- statement:
--   The Rk construction uses the rank to Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L37-L40

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module

theorem GlobalTheory.Core.Rk.rank_toMatrix {K V W ι κ : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [Fintype ι] [DecidableEq ι] [Fintype κ] (b : Basis ι K V) (c : Basis κ K W) (φ : V →ₗ[K] W) :
    (LinearMap.toMatrix b c φ).rank = finrank K (LinearMap.range φ) := by sorry
