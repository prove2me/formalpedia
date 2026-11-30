-- Prove2me | Theorems.hex_5c.hex_c4.Thm_GlobalTheory_MomOne_Transl_series
-- name    : GlobalTheory.MomOne.Transl.series
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:15:16.814166+00:00
-- url     : https://prove2.me/theorems/5cc4017f-390c-5276-b51e-354021249bda
-- title:
--   Transl: series
-- statement:
--   The Transl construction uses the series property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartHatCoeffBounds.lean#L119-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ChartHatCoeffBounds.lean#L119-L172

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RingHomPointBijective
import Definitions.hex_6e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralWeierstrassChartXyUnitSeries
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_26.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ChartHatCoeffBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Transl
variable {q : ℕ} [Fact q.Prime]

theorem GlobalTheory.MomOne.Transl.series {F G U V v ys : ℂ_[q]⟦X⟧} {s t a₁ a₃ k p g : ℂ_[q]}
    (hv : v ∈ intSer q) (hys : ys ∈ intSer q) (hv0 : ‖constantCoeff v‖ = 1) (hys0 : ‖constantCoeff ys‖ = 1)
    (hU : U = X * v) (hV : V * ys = -X ^ 3)
    (hs : s ∈ intRing q) (ht : t ∈ intRing q) (h1 : a₁ ∈ intRing q) (h3 : a₃ ∈ intRing q)
    (hk : k ∈ intRing q) (hp : p ∈ intRing q) (hg : g ∈ intRing q)
    (E₁ : (F - C s) * (U - C s * V) ^ 2 = C k * (U * V) + C p * V + C g * V ^ 2)
    (E₂ : G * (U - C s * V) = (1 + C t * V) * (F - C s) - (C t + C a₁ * F + C a₃) * (U - C s * V)) :
    Bd 1 F ∧ Bd 1 G ∧ ∀ r : ℝ, Bd r (F - C s) → ‖k‖ ≤ r ∧ ‖p‖ ≤ r := by sorry
