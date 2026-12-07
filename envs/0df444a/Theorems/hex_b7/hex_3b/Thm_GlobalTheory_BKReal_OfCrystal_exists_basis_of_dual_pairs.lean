-- Prove2me | Theorems.hex_b7.hex_3b.Thm_GlobalTheory_BKReal_OfCrystal_exists_basis_of_dual_pairs
-- name    : GlobalTheory.BKReal.OfCrystal.exists_basis_of_dual_pairs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:14:56.011499+00:00
-- url     : https://prove2.me/theorems/b73bc5bf-6216-5731-8185-0ce0cd2d4a82
-- title:
--   Of Crystal: exists basis of dual pairs
-- statement:
--   The Of Crystal construction uses the exists basis of dual pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L115-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsBreuilKisinModuleBasisOfFCrystal.lean#L115-L176

import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_68.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrismaticFCrystalValueLocalPrismAinfWittTensor
import Definitions.hex_80.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FreeOfXRegularQuotientTorsionFreeScalarTower
import Definitions.hex_aa.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBreuilKisinModuleBasisOfFCrystal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.Per PowerSeries
open GlobalTheory GlobalTheory.BKReal GlobalTheory.BKReal.OfCrystal

theorem GlobalTheory.BKReal.OfCrystal.exists_basis_of_dual_pairs {A R V I : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype I]
    (g : A → R) (ε : I → R) (h1 : ∀ τ, ε τ * ε τ = ε τ) (h2 : ∀ τ σ, τ ≠ σ → ε τ * ε σ = 0)
    (h3 : ∑ τ, ε τ = 1) (hch : ∀ τ (m m' : ℕ), m • ε τ = m' • ε τ → m = m') {n : ℕ}
    (v : Module.Basis (Fin n) R V) (N : AddSubgroup V) (hεN : ∀ τ, ∀ x ∈ N, ε τ • x ∈ N)
    (h : ∀ τ, ∃ (m : ℕ) (b : Fin m → V) (μ : Fin m → V →ₗ[R] R), (∀ k, b k ∈ N) ∧
      (∀ j k, μ j (b k) = if j = k then ε τ else 0) ∧ (∀ x, ∑ j, μ j x • b j = ε τ • x) ∧
      ∀ x ∈ N, ∀ j, ∃ f, μ j x = ε τ * g f) :
    ∃ b : Module.Basis (Fin n) R V, (∀ k, b k ∈ N) ∧
      ∀ x ∈ N, ∀ j, ∃ f : I → A, b.repr x j = ∑ τ, ε τ * g (f τ) := by sorry
