-- Prove2me | Theorems.hex_4f.hex_54.Thm_QEC_Coding_BDL26LocalizedHistoryErrorDescent_intervalPotential_adjacent
-- name    : QEC.Coding.BDL26LocalizedHistoryErrorDescent.intervalPotential_adjacent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T18:03:11.253392+00:00
-- url     : https://prove2.me/theorems/4f548eba-907a-453a-ad9c-709370b067d2
-- title:
--   BDL26 Localized History Error Descent: interval Potential adjacent
-- statement:
--   The BDL26 Localized History Error Descent construction uses the interval Potential adjacent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LocalizedHistoryErrorDescent.lean#L476-L487
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LocalizedHistoryErrorDescent.lean#L476-L487

import Definitions.hex_3b.hex_c7.Def_QEC_Coding_FiniteAlternatingConstruction_RZPhysicalXStarTransport
import Definitions.hex_95.hex_18.Def_QEC_Coding_FiniteAlternatingConstruction_HistoryErrorTelescoping
import Definitions.hex_99.hex_ef.Def_QEC_Coding_FiniteAlternatingConstruction_LocalizedHistoryErrorDescent
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26LocalizedHistoryErrorDescent
open MultiscaleDecoder BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks
open BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open scoped Classical BigOperators
variable (S : OddScale) (n : Nat) (sigma tau : TopInput S n)
variable (top : LocalizedWord S n sigma tau (TopIndex n))

theorem QEC.Coding.BDL26LocalizedHistoryErrorDescent.intervalPotential_adjacent (i : StepIndex n) :
    intervalPotential S n sigma tau top i.castSucc i.succ=edgePotential S n sigma tau top i := by sorry
