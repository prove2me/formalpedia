-- Prove2me | Theorems.hex_58.hex_b6.Thm_QEC_Coding_BDL26LocalizedHistoryErrorDescent_actual_interval
-- name    : QEC.Coding.BDL26LocalizedHistoryErrorDescent.actual_interval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T18:26:14.515341+00:00
-- url     : https://prove2.me/theorems/58b6efbb-dc7b-4a63-82ab-94d220724e39
-- title:
--   BDL26 Localized History Error Descent: actual interval
-- statement:
--   The BDL26 Localized History Error Descent construction uses the actual interval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LocalizedHistoryErrorDescent.lean#L802-L807
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/LocalizedHistoryErrorDescent.lean#L802-L807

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
variable (e : (Data S n).family.Cochain1 (TopIndex n))
variable (x : (state S (n+2)).presentation.X) (he : hammingSupport e ⊆ star S n (TopIndex n) x)

theorem QEC.Coding.BDL26LocalizedHistoryErrorDescent.actual_interval (a b : LevelIndex n) (hab : a.val≤b.val) :
    intervalMap1 (Data S n) a b hab (actualDescent S n sigma e x he a).word=
      (actualDescent S n sigma e x he b).word+correctionIntervalSum S n sigma a b+
        correctionIntervalSum S n (perturbTop S n sigma e) a b+
        (Data S n).family.coboundary0 b (actualPotential S n sigma e x he a b) := by sorry
