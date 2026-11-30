-- Prove2me | Theorems.hex_54.hex_81.Thm_GlobalTheory_GoodCharacterSum_gChi_add_sum_eq
-- name    : GlobalTheory.GoodCharacterSum.gChi_add_sum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:00:12.656184+00:00
-- url     : https://prove2.me/theorems/54815ef6-94f5-40b4-9a80-f493e85fb39f
-- title:
--   Good Character Sum: g Chi add sum eq
-- statement:
--   The Good Character Sum construction uses the g Chi add sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GChiApproximationSum.lean#L21-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GChiApproximationSum.lean#L21-L58

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_6e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TailAndSumBound
import Definitions.hex_d8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogFactorialEqSumVonMangoldtMulDiv
import Definitions.hex_5b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicitStatement
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiPowerSavingBoundStatement
import Definitions.hex_18.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiSqrtLogBoundStatement
import Definitions.hex_49.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GChiApproximationSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.GoodCharacterSum

theorem GlobalTheory.GoodCharacterSum.gChi_add_sum_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (x z : ℝ)
    (hx : 0 ≤ x) (hz : x ≤ z) :
    GlobalTheoryTheory.gChi χ x + ∑ n ∈ Icc 1 ⌊z⌋₊, (GlobalTheoryTheory.cn x n : ℂ) * χ (n : ZMod q) =
      -((x : ℂ) * (-GlobalTheoryTheory.logDerivativeAtOne χ -
        ∑ n ∈ Icc 1 ⌊z⌋₊, ((Λ n : ℝ) : ℂ) * χ (n : ZMod q) / (n : ℂ))) := by sorry
