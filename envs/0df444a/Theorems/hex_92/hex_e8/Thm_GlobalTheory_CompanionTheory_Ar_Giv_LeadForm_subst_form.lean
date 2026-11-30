-- Prove2me | Theorems.hex_92.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_subst_form
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.subst_form
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:03.624435+00:00
-- url     : https://prove2.me/theorems/92e86a23-840c-4acb-a750-5b569b910299
-- title:
--   Lead Form: subst form
-- statement:
--   The Lead Form construction uses the subst form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L137-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L137-L149

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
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

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.subst_form {K : Type} [Field K] {i : ℕ} {ι : Type} [Fintype ι]
    (c : (Fin i → K) →ₗ[K] (ι → K)) (W : ι → MvPolynomial ι K) (v : Fin i → K) :
    aeval (fun l : Fin i => ∑ j, C (c (Pi.single l 1) j) * W j) (∑ l, C (v l) * X l : MvPolynomial (Fin i) K) =
      ∑ j, C (c v j) * W j := by sorry
