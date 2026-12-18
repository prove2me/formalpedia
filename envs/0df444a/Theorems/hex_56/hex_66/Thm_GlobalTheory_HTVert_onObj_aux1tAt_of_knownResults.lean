-- Prove2me | Theorems.hex_56.hex_66.Thm_GlobalTheory_HTVert_onObj_aux1tAt_of_knownResults
-- name    : GlobalTheory.HTVert.onObj_aux1tAt_of_knownResults
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T06:55:45.912492+00:00
-- url     : https://prove2.me/theorems/566613c3-b499-559b-8496-0dbc63ed744f
-- title:
--   HTVert: on Obj aux1t At of known Results
-- statement:
--   The HTVert construction uses the on Obj aux1t At of known Results property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeTateDifferenceKilled.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamHodgeTateDifferenceKilled.lean#L35-L39

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_00.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeParameterMaxTwoStatement
import Definitions.hex_14.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticMixedVolumeKillsDifferenceStatement
import Definitions.hex_83.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeTateDifferenceKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open MvPolynomial Formalism.BasicNotions.DV

theorem GlobalTheory.HTVert.onObj_aux1tAt_of_knownResults : Hypotheses2 → HypothesesH → OnObj fun _ O _ _ _ _ => DeRhamHodgeTateDifferenceKilledAt O.Y := by sorry
