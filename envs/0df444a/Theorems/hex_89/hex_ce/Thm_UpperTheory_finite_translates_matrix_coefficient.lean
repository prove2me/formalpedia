-- Prove2me | Theorems.hex_89.hex_ce.Thm_UpperTheory_finite_translates_matrix_coefficient
-- name    : UpperTheory.finite_translates_matrix_coefficient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:30.933372+00:00
-- url     : https://prove2.me/theorems/89ceeb04-c8a4-51ba-b424-6d7ad72a5104
-- title:
--   Upper Theory: finite translates matrix coefficient
-- statement:
--   The Upper Theory construction uses the finite translates matrix coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FiniteTranslatesMatrixCoefficient.lean#L4-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FiniteTranslatesMatrixCoefficient.lean#L4-L10

import Mathlib
import Definitions.hex_c3.hex_7b.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ShiftMap
import Definitions.hex_83.hex_bc.Def_Development_AutomorphicArithmetic_WhittakerHecke_FiniteTranslatesMatrixCoefficient
import Theorems.hex_2a.hex_89.Thm_UpperTheory_Reformulated_B_ShiftMap_finite_translates_matrix_coefficient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.finite_translates_matrix_coefficient :
    ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
          (p : G →* H), Continuous p → ∀ f : H → ℂ, Continuous f →
          FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : G => fun z : H => f ((p k)⁻¹ * z))) →
          ∃ (d : ℕ) (ρ : G →* Matrix (Fin d) (Fin d) ℂ), Continuous ρ ∧
            ∀ x : G →₀ ℂ, (x.sum fun k c => c • ρ k) = 0 → ∀ z, (x.sum fun k c => c * f ((p k)⁻¹ * z)) = 0 := by sorry
