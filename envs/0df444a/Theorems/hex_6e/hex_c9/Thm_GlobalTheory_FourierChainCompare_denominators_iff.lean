-- Prove2me | Theorems.hex_6e.hex_c9.Thm_GlobalTheory_FourierChainCompare_denominators_iff
-- name    : GlobalTheory.FourierChainCompare.denominators_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-24T17:54:16.327162+00:00
-- url     : https://prove2.me/theorems/6ec98876-870d-46b8-9f35-7b0d1700e91f
-- title:
--   Fourier Chain Compare: denominators iff
-- statement:
--   The Fourier Chain Compare construction uses the denominators iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AddCharMemValuationSubring.lean#L232-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AddCharMemValuationSubring.lean#L232-L236

import Mathlib
import Definitions.hex_c6.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_FourierCoeffIntSt
import Definitions.hex_84.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PerfectPairings
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupLawCompMulNZero
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EqZeroOrSingleOfDegreeLtTwo
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.IndefiniteRowSideFullHecke.PerfectPairings
open GlobalTheory GlobalTheory.FourierChainCompare
variable {A B K : Type} [AddCommGroup A] [AddCommGroup B] [Field K] [Fintype A] [Fintype B]

theorem GlobalTheory.FourierChainCompare.denominators_iff {e : A → B → Kˣ} (he : IsPerfectPairing e) (O : Subring K) (φ : A → K)
    (t : B) :
    ((Fintype.card A : K) * ((Fintype.card A : K)⁻¹ * ∑ b, φ b * chr he t (-b)) ∈ O ∨
      (Fintype.card A : K) = 0) ↔ ((Fintype.card B : ℕ) : K) * IndefiniteRowSideFullHecke.PerfectPairings.fourierCoeff e φ t ∈ O := by sorry
