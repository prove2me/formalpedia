-- Prove2me | Theorems.hex_cf.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_entry_eq
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.entry_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:59:30.251207+00:00
-- url     : https://prove2.me/theorems/cf21a935-cd6d-5ea4-b45f-9fdc40deb171
-- title:
--   Gram Smooth: entry eq
-- statement:
--   The Gram Smooth construction uses the entry eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L72-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L72-L109

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_8f.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PeriodGramSmoothPunctured
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HodgeMetric GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth
open Matrix Filter Topology GroundTheory.Heights₂.Heights.Regular
open scoped ContDiff
variable {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.entry_eq (H : Matrix (Fin g) (Fin g) ℂ) (p : Fin g ⊕ Fin g → Fin g → ℂ)
    (Em : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ) (hE : Em.det ≠ 0)
    (him : ∀ i j, (p i ⬝ᵥ H *ᵥ star (p j)).im = Em i j) :
    (realPeriods p).det ≠ 0 ∧ ∀ k l, H k l =
      (coordForm p Em (.inr k) (.inl l) : ℂ) + Complex.I * (coordForm p Em (.inl k) (.inl l) : ℂ) := by sorry
