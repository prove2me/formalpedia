-- Prove2me | Theorems.hex_91.hex_cf.Thm_GlobalTheory_T_exists_recurrence_polynomial
-- name    : GlobalTheory.T.exists_recurrence_polynomial
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:30:32.927085+00:00
-- url     : https://prove2.me/theorems/91cff9d9-63ed-5d41-92a0-aafe0bc8405c
-- title:
--   T: exists recurrence polynomial
-- statement:
--   The T construction uses the exists recurrence polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRecurrencePolynomialStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRecurrencePolynomialStatement.lean#L6-L12

import Mathlib
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRecurrencePolynomial
import Definitions.hex_90.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_CommonEigenvectors_KillPoly
import Definitions.hex_be.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRecurrencePolynomialStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_recurrence_polynomial : ∀ (G : Type) [Group G] (a : ℝ → G) (F₀ : G → ℂ) (S : Submodule ℂ (ℝ → ℂ)), (∀ s t, a (s + t) = a s * a t) →
  (∀ g, Continuous fun t => F₀ (a t * g)) → FiniteDimensional ℂ S → (∀ g, (fun t => F₀ (a t * g)) ∈ S) →
  ∃ p : ℂ[X], p.Monic ∧ p.natDegree ≤ Module.finrank ℂ S ∧ (∀ g, ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * F₀ (a j * g) = 0) ∧
    ∀ z, p.IsRoot z → ∃ c : ℂ, z = Complex.exp c ∧
      ∃ F ∈ Submodule.span ℂ (Set.range fun t : ℝ => fun g => F₀ (a t * g)), F ≠ 0 ∧
        ∀ (t : ℝ) g, F (a t * g) = Complex.exp (c * t) * F g := by sorry
