-- Prove2me | Theorems.hex_9a.hex_19.Thm_GlobalTheory_CompanionTheory_SegTwo_exists_unique_sub
-- name    : GlobalTheory.CompanionTheory.SegTwo.exists_unique_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:27:00.771988+00:00
-- url     : https://prove2.me/theorems/9a19cb54-07e8-5847-8bfb-ba190aa1ce63
-- title:
--   Seg Two: exists unique sub
-- statement:
--   The Seg Two construction uses the exists unique sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToQuotEqZeroIff.lean#L46-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ToQuotEqZeroIff.lean#L46-L153

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegTwo.exists_unique_sub {s N : ℕ} {d : Fin s → ℕ} (e : (Σ a, Fin (d a)) ≃ Fin N) {V Y₀ Y₁ : Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Y₀] [Module ℂ Y₀] [AddCommGroup Y₁] [Module ℂ Y₁]
    {P : Representation ℂ (GL (Fin N) k) V} (hP : IsSmooth P) (hfl : HasFiniteLength P)
    (hne : (⊥ : Subrepresentation P) ≠ ⊤) (hred : ¬ P.IsIrreducible)
    {τ₀ : Representation ℂ (Levi k fun a => Fin (d a)) Y₀}
    {τ₁ : Representation ℂ (Levi k fun a => Fin (d a)) Y₁}
    (h₀ : τ₀.IsIrreducible) (h₁ : τ₁.IsIrreducible)
    (m₀ : jhMult τ₀ (jac e P) ≤ 1) (m₁ : jhMult τ₁ (jac e P) ≤ 1)
    (hcase : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      (τ : Representation ℂ (Levi k fun a => Fin (d a)) Y), τ.IsIrreducible → IsSubquotient τ (jac e P) →
        Nonempty (τ.Equiv τ₀) ∨ Nonempty (τ.Equiv τ₁))
    (hF : ∀ S : Subrepresentation P, S.toRepresentation.IsIrreducible →
      ∃ q : (jac e S.toRepresentation).IntertwiningMap τ₀, Function.Surjective q)
    (hQ : ∀ (U : Type) [AddCommGroup U] [Module ℂ U] (Q : Representation ℂ (GL (Fin N) k) U),
      IsSmooth Q → Q.IsIrreducible → IsSubquotient Q P →
        IsSubquotient τ₀ (jac e Q) ∨ IsSubquotient τ₁ (jac e Q))
    (hJ : ∀ S : Subrepresentation P, S.toRepresentation.IsIrreducible →
      HasFiniteLength (jac e S.toRepresentation)) :
    ∃ S : Subrepresentation P, S.toRepresentation.IsIrreducible ∧
      (∀ S' : Subrepresentation P, S'.toRepresentation.IsIrreducible → S' = S) ∧
      Nonempty ((jac e S.toRepresentation).Equiv τ₀) := by sorry
