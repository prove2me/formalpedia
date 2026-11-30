-- Prove2me | Theorems.hex_94.hex_54.Thm_GlobalTheory_CompanionTheory_UnramDual_dual_of_basis
-- name    : GlobalTheory.CompanionTheory.UnramDual.dual_of_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:11.765285+00:00
-- url     : https://prove2.me/theorems/9454665f-a262-4b0b-819c-9a1d018d8216
-- title:
--   Unram Dual: dual of basis
-- statement:
--   The Unram Dual construction uses the dual of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L158-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDualFamilyHolds.lean#L158-L252

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem GlobalTheory.CompanionTheory.UnramDual.dual_of_basis (σ : E ≃ₐ[k] E) (b : Module.Basis (Fin (Module.finrank k E)) k E)
    (hbi : ∀ i, b i ∈ intO E) (hbr : ∀ x : E, x ∈ intO E ↔ ∀ i, b.repr x i ∈ intO k)
    (hres : ∀ j : ℕ, 0 < j → j < Module.finrank k E →
      ∃ x : E, x ∈ intO E ∧ valuation E ((σ ^ j) x - x) = 1) :
    (∃ a : E, a ∈ intO E ∧ ∑ j ∈ Finset.range (Module.finrank k E), (σ ^ j) a = 1) ∧
    ∃ x y : Fin (Module.finrank k E) → E, (∀ i, x i ∈ intO E ∧ y i ∈ intO E) ∧
      ∀ j < Module.finrank k E, ∑ i, x i * (σ ^ j) (y i) = if j = 0 then 1 else 0 := by sorry
