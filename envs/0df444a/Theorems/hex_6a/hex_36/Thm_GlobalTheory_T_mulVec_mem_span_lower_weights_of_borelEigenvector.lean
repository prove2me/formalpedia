-- Prove2me | Theorems.hex_6a.hex_36.Thm_GlobalTheory_T_mulVec_mem_span_lower_weights_of_borelEigenvector
-- name    : GlobalTheory.T.mulVec_mem_span_lower_weights_of_borelEigenvector
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:36:07.337497+00:00
-- url     : https://prove2.me/theorems/6a3637b3-d4ec-5e24-8cb8-1bf4ab07eac1
-- title:
--   T: mul Vec mem span lower weights of borel Eigenvector
-- statement:
--   The T construction uses the mul Vec mem span lower weights of borel Eigenvector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemSpanLowerWeightsOfBorelEigenvectorStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemSpanLowerWeightsOfBorelEigenvectorStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvector
import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_3d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvectorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mulVec_mem_span_lower_weights_of_borelEigenvector : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (v : ι → ℂ) (lam : Fin n → ℤ), IsBEig Φ v lam → ∀ B : GL (Fin n) ℂ, Φ B *ᵥ v ∈ Sle Φ lam := by sorry
