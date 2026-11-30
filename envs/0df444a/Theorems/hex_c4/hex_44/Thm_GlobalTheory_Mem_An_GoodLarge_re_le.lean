-- Prove2me | Theorems.hex_c4.hex_44.Thm_GlobalTheory_Mem_An_GoodLarge_re_le
-- name    : GlobalTheory.Mem.An.GoodLarge.re_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:45:42.616274+00:00
-- url     : https://prove2.me/theorems/c444802b-d9eb-5465-93bd-4c98f7659c6a
-- title:
--   Good Large: re le
-- statement:
--   The Good Large construction uses the re le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiChiSqrtLogBound.lean#L82-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PsiChiSqrtLogBound.lean#L82-L117

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumIndicatorLeZsumR
import Definitions.hex_c6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0TruncatedExplicitFormulaStatement
import Definitions.hex_12.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PsiChiSqrtLogBound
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.GoodLarge

theorem GlobalTheory.Mem.An.GoodLarge.re_le (hZ : Formalism.ZeroFreeDirichlet.ZFRDirichlet) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (Q : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 0 < Q → χ ≠ 1 → GlobalTheoryTheory.GoodFor Q χ →
      ∀ s : ℝ, 1 ≤ s → Real.log q ≤ s → ∀ ρ ∈ zerosIn χ 0 (Real.exp s), ρ.re ≤ 1 - c / s := by sorry
