-- Prove2me | Theorems.hex_d1.hex_56.Thm_GlobalTheory_T_chow_form_fibre_specialization
-- name    : GlobalTheory.T.chow_form_fibre_specialization
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:40:32.971684+00:00
-- url     : https://prove2.me/theorems/d1565cd0-5903-529d-a3d0-f5dcda0b614a
-- title:
--   T: chow form fibre specialization
-- statement:
--   The T construction uses the chow form fibre specialization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChowFormFibreSpecializationStatement.lean#L10-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ChowFormFibreSpecializationStatement.lean#L10-L17

import Mathlib
import Definitions.hex_e1.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecialization
import Definitions.hex_5a.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsSigmaCompactConeInter
import Definitions.hex_44.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormSpecializationProportionalStatement
import Definitions.hex_4e.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChowFormFibreSpecializationStatement
import Theorems.hex_66.hex_e1.Thm_GlobalTheory_CompanionTheory_Relay_chow_form_fibre_specialization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chow_form_fibre_specialization : ∀ (n e δ : ℕ) (h : HermNorm n) (W : Ideal (MvPolynomial (Fin n) ℂ))
  (g : MvPolynomial (Fin (e + 1) × Fin n) ℂ) (π : Fin (e + 1) → Fin n → ℂ) (u₀ : Fin n → ℂ),
  IsProjPrime W → IsChowForm W (e + 1) g → IsMultiHomog δ g →
  (fibrePts (coneSet h W) π).encard = δ →
  eval (consGroup u₀ (nrmGroups h e (coefRows h π))) g ≠ 0 →
    ∃ c : ℂ, c ≠ 0 ∧ ∀ u : Fin n → ℂ, eval (consGroup u (nrmGroups h e (coefRows h π))) g =
      c * ∏ᶠ y ∈ fibrePts (coneSet h W) π, ∑ j, u j * h.pointOf y j := by sorry
