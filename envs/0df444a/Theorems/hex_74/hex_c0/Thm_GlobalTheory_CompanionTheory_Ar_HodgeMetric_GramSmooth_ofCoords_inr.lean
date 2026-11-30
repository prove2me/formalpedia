-- Prove2me | Theorems.hex_74.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_HodgeMetric_GramSmooth_ofCoords_inr
-- name    : GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.ofCoords_inr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:59:32.322548+00:00
-- url     : https://prove2.me/theorems/74c0521b-6867-5fa8-ad41-e11c2666f718
-- title:
--   Gram Smooth: of Coords inr
-- statement:
--   The Gram Smooth construction uses the of Coords inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PeriodGramSmoothPunctured.lean#L58-L62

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

theorem GlobalTheory.CompanionTheory.Ar.HodgeMetric.GramSmooth.ofCoords_inr (k : Fin g) : ofCoords (Pi.single (.inr k) 1) = Pi.single k Complex.I := by sorry
