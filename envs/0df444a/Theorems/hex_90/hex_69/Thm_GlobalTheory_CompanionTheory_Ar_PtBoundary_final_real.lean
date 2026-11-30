-- Prove2me | Theorems.hex_90.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_PtBoundary_final_real
-- name    : GlobalTheory.CompanionTheory.Ar.PtBoundary.final_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:00:35.33313+00:00
-- url     : https://prove2.me/theorems/9069dd3d-6e82-54bd-b44b-8e73b1465f59
-- title:
--   Pt Boundary: final real
-- statement:
--   The Pt Boundary construction uses the final real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HermitianBundleQuotientDegreeBound.lean#L105-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/HermitianBundleQuotientDegreeBound.lean#L105-L119

import Mathlib
import Definitions.hex_6d.hex_51.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsOrthFull
import Definitions.hex_8c.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_PExactSequence
import Definitions.hex_ed.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_ArithDegreeExact
import Definitions.hex_15.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Slopes
import Definitions.hex_c9.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SlopeBoundComparableMetricStatement
import Definitions.hex_c7.hex_41.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeFullRankSublatticeStatement
import Definitions.hex_2d.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_NormalizedDegreeBoundedMapStatement
import Definitions.hex_f5.hex_83.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HermitianBundleQuotientDegreeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights NumberField TensorProduct ComplexAt GlobalTheory.CompanionTheory.Ar Matrix
open scoped BigOperators ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PtBoundary
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CompanionTheory.Ar.PtBoundary.final_real (C L ρ m x g : ℝ) (hC : 1 ≤ C) (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hm : 0 ≤ m) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (hρg : ρ ≤ g) (hmx : m ≤ x + g * L) :
    C * Real.log (2 + ρ + m) + L / 2 ≤
      (C + g + g * L + L) * Real.log (2 + (C + g + g * L + L) + x) + (C + g + g * L + L) := by sorry
