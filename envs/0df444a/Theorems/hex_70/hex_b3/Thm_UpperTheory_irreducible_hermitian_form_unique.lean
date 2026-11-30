-- Prove2me | Theorems.hex_70.hex_b3.Thm_UpperTheory_irreducible_hermitian_form_unique
-- name    : UpperTheory.irreducible_hermitian_form_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:31:50.597743+00:00
-- url     : https://prove2.me/theorems/70b3e89f-864f-4d9c-803f-383dc2208924
-- title:
--   Upper Theory: irreducible hermitian form unique
-- statement:
--   The Upper Theory construction uses the irreducible hermitian form unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/IrreducibleHermitianFormUnique.lean#L14-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/IrreducibleHermitianFormUnique.lean#L14-L95

import Mathlib
import Definitions.hex_77.hex_3e.Def_Development_AutomorphicArithmetic_AdelicQuotients_InvariantSesquilinearFormEqSmulOfIrreducible
import Definitions.hex_46.hex_09.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsOrthonormalBasisSesquilinear
import Definitions.hex_7b.hex_83.Def_Development_AutomorphicArithmetic_AdelicQuotients_IrreducibleHermitianFormUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.irreducible_hermitian_form_unique :
    ∀ {G V : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V] (ρ : G →* Module.End ℂ V)
      (_hI : ∀ W : Submodule ℂ V, (∀ g, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
      (B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ) (_hh : ∀ a b, B b a = star (B a b)) (_hp : ∀ a, a ≠ 0 → 0 < (B a a).re)
      (_hinv : ∀ g a b, B (ρ g a) (ρ g b) = B a b) (_hm : ∀ a b, Measurable fun g => B (ρ g a) b) (a b c d : V),
      ∫ g, B (ρ g a) b * star (B (ρ g c) d) ∂μ = ((μ.real Set.univ / (Module.finrank ℂ V : ℝ) : ℝ) : ℂ) * B a c * star (B b d) := by sorry
