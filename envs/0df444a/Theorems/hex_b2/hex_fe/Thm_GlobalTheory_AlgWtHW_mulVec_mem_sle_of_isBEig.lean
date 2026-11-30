-- Prove2me | Theorems.hex_b2.hex_fe.Thm_GlobalTheory_AlgWtHW_mulVec_mem_sle_of_isBEig
-- name    : GlobalTheory.AlgWtHW.mulVec_mem_sle_of_isBEig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:32:34.544196+00:00
-- url     : https://prove2.me/theorems/b2fec337-2c4c-559c-8c4c-b0d621de6ee3
-- title:
--   Alg Wt HW: mul Vec mem sle of is BEig
-- statement:
--   The Alg Wt HW construction uses the mul Vec mem sle of is BEig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemSpanLowerWeightsOfBorelEigenvector.lean#L12-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MulVecMemSpanLowerWeightsOfBorelEigenvector.lean#L12-L55

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_68.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTransvectionMulVecMemSpanWeightVectorsDominStatement
import Definitions.hex_06.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerTriangularGLComplexInductionStatement
import Definitions.hex_99.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLUDecompositionOfLeadingMinorsNeZeroStatement
import Definitions.hex_25.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteShiftsVanishingLeadingMinorStatement
import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyRepMulVecMemOfCofiniteScalarShiftStatement
import Definitions.hex_3c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemSpanLowerWeightsOfBorelEigenvector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP NumberField GlobalTheory.AlgWtHW
open GlobalTheory GlobalTheory.AlgWtHW

theorem GlobalTheory.AlgWtHW.mulVec_mem_sle_of_isBEig : ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (Φ : GL (Fin n) ℂ → Matrix ι ι ℂ), IsPolyRep Φ → ∀ (v : ι → ℂ) (lam : Fin n → ℤ), IsBEig Φ v lam → ∀ B : GL (Fin n) ℂ, Φ B *ᵥ v ∈ Sle Φ lam := by sorry
