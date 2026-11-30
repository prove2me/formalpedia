-- Prove2me | Theorems.hex_c7.hex_b5.Thm_GlobalTheory_CompanionTheory_AlmostFinite_afg_mid
-- name    : GlobalTheory.CompanionTheory.AlmostFinite.afg_mid
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:36:43.341744+00:00
-- url     : https://prove2.me/theorems/c7b593e0-9a19-52ad-8b5c-31a2db1ecacc
-- title:
--   Almost Finite: afg mid
-- statement:
--   The Almost Finite construction uses the afg mid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L126-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlmostFinitelyGeneratedSerreClass.lean#L126-L141

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
variable {R : Type} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem GlobalTheory.CompanionTheory.AlmostFinite.afg_mid {I : Ideal R} {c : R} (hI : I.FG) (hnil : IsNilpotent I)
    (hc : ∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I)
    {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup M₃] [Module R M₃] (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃)
    (hfg : Function.Exact f g) (h₁ : AFG c M₁) (h₃ : AFG c M₃) : AFG c M₂ := by sorry
