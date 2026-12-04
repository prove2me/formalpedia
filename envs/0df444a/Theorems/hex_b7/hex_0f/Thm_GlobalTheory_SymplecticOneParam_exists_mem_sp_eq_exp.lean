-- Prove2me | Theorems.hex_b7.hex_0f.Thm_GlobalTheory_SymplecticOneParam_exists_mem_sp_eq_exp
-- name    : GlobalTheory.SymplecticOneParam.exists_mem_sp_eq_exp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T16:49:14.794428+00:00
-- url     : https://prove2.me/theorems/b70f4686-2460-55f9-8e17-e67a8d2833ba
-- title:
--   Symplectic One Param: exists mem sp eq exp
-- statement:
--   The Symplectic One Param construction uses the exists mem sp eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSymplecticLieEqExpOneParam.lean#L53-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSymplecticLieEqExpOneParam.lean#L53-L77

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffOfContinuousOneParameter
import Definitions.hex_ba.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSymplecticLieEqExpOneParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOneParam
variable {l : Type} [Fintype l] [DecidableEq l]

theorem GlobalTheory.SymplecticOneParam.exists_mem_sp_eq_exp : ∀ (l : Type) [Fintype l] [DecidableEq l] (g : ℝ → Matrix (l ⊕ l) (l ⊕ l) ℝ),
    Continuous g → g 0 = 1 →
    (∀ s t, g (s + t) = g s * g t) → (∀ t, g t ∈ Matrix.symplecticGroup l ℝ) →
    ∃ Z ∈ LieAlgebra.Symplectic.sp l ℝ, ∀ t : ℝ, g t = NormedSpace.exp (t • Z) := by sorry
