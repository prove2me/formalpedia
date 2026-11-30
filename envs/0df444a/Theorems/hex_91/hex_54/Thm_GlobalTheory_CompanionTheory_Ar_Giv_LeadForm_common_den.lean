-- Prove2me | Theorems.hex_91.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_common_den
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.common_den
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:20:54.547245+00:00
-- url     : https://prove2.me/theorems/91544e0c-b32a-5849-9260-cc352bc8cd91
-- title:
--   Lead Form: common den
-- statement:
--   The Lead Form construction uses the common den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalLeadingForm.lean#L12-L22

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.common_den {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (S : Submonoid R) (M : Submodule R V)
    (Y : Finset V) [DecidableEq V] (h : ∀ y ∈ Y, ∃ s ∈ S, s • y ∈ M) : ∃ s ∈ S, ∀ y ∈ Y, s • y ∈ M := by sorry
