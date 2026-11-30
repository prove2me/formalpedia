-- Prove2me | Theorems.hex_81.hex_93.Thm_GlobalTheory_AlgWtHW_lowerTransvection_mulVec_mem_Sle
-- name    : GlobalTheory.AlgWtHW.lowerTransvection_mulVec_mem_Sle
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:57:51.144813+00:00
-- url     : https://prove2.me/theorems/819386bf-4507-4904-a82f-7c25656dc094
-- title:
--   Alg Wt HW: lower Transvection mul Vec mem Sle
-- statement:
--   The Alg Wt HW construction uses the lower Transvection mul Vec mem Sle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean#L184-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LowerTransvectionMulVecMemSpanWeightVectorsDomin.lean#L184-L204

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_a4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDomin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
noncomputable section
open GlobalTheory GlobalTheory.AlgWtHW
open Polynomial LowerTransv

theorem GlobalTheory.AlgWtHW.lowerTransvection_mulVec_mem_Sle : ∀ {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (lam ν : Fin n → ℤ), DomLE ν lam →
    ∀ (w : ι → ℂ), IsWtVec Φ ν w → ∀ (i j : Fin n), j < i → ∀ (s : ℂ) (T : GL (Fin n) ℂ),
    T.val = transvection i j s → Φ T *ᵥ w ∈ Sle Φ lam := by sorry
