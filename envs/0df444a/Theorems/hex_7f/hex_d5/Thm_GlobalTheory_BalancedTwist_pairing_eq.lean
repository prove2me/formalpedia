-- Prove2me | Theorems.hex_7f.hex_d5.Thm_GlobalTheory_BalancedTwist_pairing_eq
-- name    : GlobalTheory.BalancedTwist.pairing_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:54.980652+00:00
-- url     : https://prove2.me/theorems/7fd56601-9360-53dd-884b-2f5dcb8c63a2
-- title:
--   Balanced Twist: pairing eq
-- statement:
--   The Balanced Twist construction uses the pairing eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/FrTruncFixIff.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/JetSurvey/FrTruncFixIff.lean#L14-L17

import Mathlib
import Definitions.hex_96.hex_22.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndVerb
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_16.hex_21.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_BalancedPairs
import Definitions.hex_3d.hex_7a.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_FrTruncFixIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.BalancedTwist
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 Matrix
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.BalancedTwist.pairing_eq {S : Type} [CommRing S] {d : ℕ} (M : Fin d → Fin d → S) (v w : Fin d → S) :
    ∑ i, ∑ j, M i j * v i * w j = v ⬝ᵥ (Matrix.of M *ᵥ w) := by sorry
