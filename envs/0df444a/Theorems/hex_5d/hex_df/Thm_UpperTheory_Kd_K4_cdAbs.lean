-- Prove2me | Theorems.hex_5d.hex_df.Thm_UpperTheory_Kd_K4_cdAbs
-- name    : UpperTheory.Kd.K4.cdAbs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T18:36:35.811072+00:00
-- url     : https://prove2.me/theorems/5ddff820-ec81-58ce-b750-de4561a69e02
-- title:
--   K4: cd Abs
-- statement:
--   The K4 construction uses the cd Abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/CountSpanEqZero.lean#L73-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/CountSpanEqZero.lean#L73-L132

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_8f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassGroupAffineCurveDivisibleCharZeroStatement
import Definitions.hex_e1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationEqOneOfPowEqSpanStatement
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmodule
import Definitions.hex_fc.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CountSpanEqZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups

theorem UpperTheory.Kd.K4.cdAbs :
    ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k[X] K] [Algebra (RatFunc k) K] [IsScalarTower k[X] (RatFunc k) K] [FiniteDimensional (RatFunc k) K] (m m' : ℕ) (f : K), 0 < m → 0 < m' → f ≠ 0 →
      (∀ B : ValuationSubring K, (∀ p : k[X], algebraMap k[X] K p ∈ B) → ∃ c : K, c ≠ 0 ∧ B.valuation (f / c ^ m) = 1) →
      ∃ h : K, h ≠ 0 ∧ ∀ B : ValuationSubring K, (∀ p : k[X], algebraMap k[X] K p ∈ B) → ∃ c : K, c ≠ 0 ∧ B.valuation (f / h ^ m / c ^ (m * m')) = 1 := by sorry
