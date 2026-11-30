-- Prove2me | Theorems.hex_ab.hex_99.Thm_GlobalTheory_CompanionTheory_CosieveBC_tens_five
-- name    : GlobalTheory.CompanionTheory.CosieveBC.tens_five
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:39:34.498064+00:00
-- url     : https://prove2.me/theorems/ab991909-f4ff-5919-ac8c-79f1abf87f69
-- title:
--   Cosieve BC: tens five
-- statement:
--   The Cosieve BC construction uses the tens five property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BalancedLiftTmul.lean#L106-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BalancedLiftTmul.lean#L106-L133

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_12.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MemBoundariesZeroIff
import Definitions.hex_a4.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCover
import Definitions.hex_15.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BalancedLiftTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CosieveBC
variable (R : Type) [CommRing R] {ι : Type} {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
variable {R}
variable {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {P : Type w'} [AddCommGroup P]
variable [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.CosieveBC.tens_five [∀ i, Module.Flat R (N i)] {M₁ M₂ M₃ M₄ M₅ : ι → Type w}
    [∀ i, AddCommGroup (M₁ i)] [∀ i, Module R (M₁ i)] [∀ i, AddCommGroup (M₂ i)] [∀ i, Module R (M₂ i)]
    [∀ i, AddCommGroup (M₃ i)] [∀ i, Module R (M₃ i)] [∀ i, AddCommGroup (M₄ i)] [∀ i, Module R (M₄ i)]
    [∀ i, AddCommGroup (M₅ i)] [∀ i, Module R (M₅ i)]
    {P₁ P₂ P₃ P₄ P₅ : Type w'} [AddCommGroup P₁] [AddCommGroup P₂] [AddCommGroup P₃] [AddCommGroup P₄] [AddCommGroup P₅]
    (a₁ : ∀ i, M₁ i →ₗ[R] M₂ i) (a₂ : ∀ i, M₂ i →ₗ[R] M₃ i) (a₃ : ∀ i, M₃ i →ₗ[R] M₄ i) (a₄ : ∀ i, M₄ i →ₗ[R] M₅ i)
    (b₁ : P₁ →+ P₂) (b₂ : P₂ →+ P₃) (b₃ : P₃ →+ P₄) (b₄ : P₄ →+ P₅)
    (ea₁ : ∀ i, Function.Exact (a₁ i) (a₂ i)) (ea₂ : ∀ i, Function.Exact (a₂ i) (a₃ i))
    (ea₃ : ∀ i, Function.Exact (a₃ i) (a₄ i))
    (eb₁ : Function.Exact b₁ b₂) (eb₂ : Function.Exact b₂ b₃) (eb₃ : Function.Exact b₃ b₄)
    {p₁ : ∀ i, N i → M₁ i → P₁} {p₂ : ∀ i, N i → M₂ i → P₂} {p₃ : ∀ i, N i → M₃ i → P₃}
    {p₄ : ∀ i, N i → M₄ i → P₄} {p₅ : ∀ i, N i → M₅ i → P₅}
    (B₁ : Bal R p₁) (B₂ : Bal R p₂) (B₃ : Bal R p₃) (B₄ : Bal R p₄) (B₅ : Bal R p₅)
    (c₁ : ∀ i n x, b₁ (p₁ i n x) = p₂ i n (a₁ i x)) (c₂ : ∀ i n x, b₂ (p₂ i n x) = p₃ i n (a₂ i x))
    (c₃ : ∀ i n x, b₃ (p₃ i n x) = p₄ i n (a₃ i x)) (c₄ : ∀ i n x, b₄ (p₄ i n x) = p₅ i n (a₄ i x))
    (t₁ : Tens R (N := N) (M := M₁) (M' := P₁) p₁) (t₂ : Tens R (N := N) (M := M₂) (M' := P₂) p₂)
    (t₄ : Tens R (N := N) (M := M₄) (M' := P₄) p₄) (t₅ : Tens R (N := N) (M := M₅) (M' := P₅) p₅) :
    Tens R (N := N) (M := M₃) (M' := P₃) p₃ := by sorry
