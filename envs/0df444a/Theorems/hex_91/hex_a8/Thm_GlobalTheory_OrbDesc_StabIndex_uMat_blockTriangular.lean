-- Prove2me | Theorems.hex_91.hex_a8.Thm_GlobalTheory_OrbDesc_StabIndex_uMat_blockTriangular
-- name    : GlobalTheory.OrbDesc.StabIndex.uMat_blockTriangular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:26:17.453854+00:00
-- url     : https://prove2.me/theorems/91a88091-4e30-554d-839e-674d5922bf52
-- title:
--   Stab Index: u Mat block Triangular
-- statement:
--   The Stab Index construction uses the u Mat block Triangular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroCentralizerParabolicCosetStabilize.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroCentralizerParabolicCosetStabilize.lean#L53-L59

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_1a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroCentralizerParabolicCosetStabilize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.StabIndex
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ℕ}

theorem GlobalTheory.OrbDesc.StabIndex.uMat_blockTriangular (e : ι ≃ Fin a ⊕ Fin b) (X : Fin a → Fin b → K) :
    (uMat e X).BlockTriangular (side e) := by sorry
