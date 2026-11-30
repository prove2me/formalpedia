-- Prove2me | Theorems.hex_71.hex_41.Thm_GlobalTheory_KroneckerCongruence_toGQ_mul
-- name    : GlobalTheory.KroneckerCongruence.toGQ_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:22:59.563215+00:00
-- url     : https://prove2.me/theorems/7141fce6-d024-5146-803d-33ce03a2d2cf
-- title:
--   Kronecker Congruence: to GQ mul
-- statement:
--   The Kronecker Congruence construction uses the to GQ mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L127-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HahnSeriesCoeffRingHomMapCoeff.lean#L127-L133

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_2e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HahnSeriesCoeffRingHomMapCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
noncomputable section
open GlobalTheory GlobalTheory.KroneckerCongruence

theorem GlobalTheory.KroneckerCongruence.toGQ_mul (γ : SL(2, ℤ)) (m : Matrix (Fin 2) (Fin 2) ℤ) (h : 0 < m.det) :
    toGQ ((γ : Matrix (Fin 2) (Fin 2) ℤ) * m) = ofSL γ * toGQ m := by sorry
