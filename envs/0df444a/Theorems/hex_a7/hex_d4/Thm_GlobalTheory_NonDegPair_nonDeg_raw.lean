-- Prove2me | Theorems.hex_a7.hex_d4.Thm_GlobalTheory_NonDegPair_nonDeg_raw
-- name    : GlobalTheory.NonDegPair.nonDeg_raw
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:58:31.507209+00:00
-- url     : https://prove2.me/theorems/a7d4755c-eefe-51d4-83a6-6762d70ee1ff
-- title:
--   Non Deg Pair: non Deg raw
-- statement:
--   The Non Deg Pair construction uses the non Deg raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateAndRowConditionTwoPairsOfPlaces.lean#L101-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NonDegenerateAndRowConditionTwoPairsOfPlaces.lean#L101-L114

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairData
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_ba.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsPairDataStatement
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerateStatement
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlaces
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
open GlobalTheory GlobalTheory.NonDegPair
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare GlobalTheory.RowLawPair
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {dd : ℕ}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
  {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] (p : PairData Y d I)

theorem GlobalTheory.NonDegPair.nonDeg_raw (h : NDG Y) : NonDeg (Y.raw p) V := by sorry
