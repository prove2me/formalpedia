-- Prove2me | Theorems.hex_da.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_den_of_span
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.den_of_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:21:21.746186+00:00
-- url     : https://prove2.me/theorems/da24c245-eb33-5e9c-92f8-1a629039a1c4
-- title:
--   Lead Form: den of span
-- statement:
--   The Lead Form construction uses the den of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L24-L28

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
import Theorems.hex_90.hex_bd.Thm_UpperTheory_Reformulated_B_SpanDenominator_den_of_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.den_of_span {K : Type} [Field K] [NumberField K] {i : ℕ} (P : Ideal (𝓞 K)) [P.IsPrime]
    (M : Submodule (𝓞 K) (Fin i → K)) (x : Fin i → K)
    (hx : x ∈ Submodule.span (Localization.subalgebra.ofField K P.primeCompl P.primeCompl_le_nonZeroDivisors)
      (M : Set (Fin i → K))) : ∃ s ∈ P.primeCompl, s • x ∈ M := by sorry
