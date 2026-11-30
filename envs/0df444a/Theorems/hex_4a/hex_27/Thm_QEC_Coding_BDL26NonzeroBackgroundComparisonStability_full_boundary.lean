-- Prove2me | Theorems.hex_4a.hex_27.Thm_QEC_Coding_BDL26NonzeroBackgroundComparisonStability_full_boundary
-- name    : QEC.Coding.BDL26NonzeroBackgroundComparisonStability.full_boundary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-19T14:17:40.306784+00:00
-- url     : https://prove2.me/theorems/4a27cf2f-49b5-4497-b152-94a948190390
-- title:
--   BDL26 Nonzero Background Comparison Stability: full boundary
-- statement:
--   The BDL26 Nonzero Background Comparison Stability construction uses the full boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NonzeroBackgroundComparisonStability.lean#L301-L309
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/NonzeroBackgroundComparisonStability.lean#L301-L309

import Definitions.hex_ec.hex_58.Def_QEC_Coding_FiniteAlternatingConstruction_AllDepthBottomComparisonStability
import Definitions.hex_01.hex_45.Def_QEC_Coding_FiniteAlternatingConstruction_NonzeroBackgroundComparisonStability
import Theorems.hex_e2.hex_14.Thm_QEC_Coding_BDL26HistoryLogicalResidual_suffix_delta0
import Theorems.hex_1d.hex_85.Thm_QEC_Coding_BDL26HistoryLogicalResidual_suffix_delta1

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26NonzeroBackgroundComparisonStability
open MultiscaleDecoder BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26IndexedDecoder BDL26OwnerIncidenceMasks
open BDL26HistorySyndromeSensitivity BDL26HistoryErrorTelescoping
open BDL26HistoryLogicalResidual (suffix_delta0 suffix_delta1)
open BDL26RZMap1CoordinateBridge
open scoped Classical BigOperators

theorem QEC.Coding.BDL26NonzeroBackgroundComparisonStability.full_boundary (S : OddScale) (n : Nat) (B : Nat)
    (large : 14*B+16 ≤ S.half) (sigma0 : TopInput S n)
    (zero : BDL26AllDepthBottomComparisonStability.baseReadout S n sigma0=0) (g : TopWord S n)
    (budget : HammingWeight g ≤ B) (e : TopWord S n) (x : (state S (n+2)).presentation.X)
    (support : hammingSupport e ⊆ BDL26LocalizedHistoryErrorDescent.star S n (TopIndex n) x) :
    BDL26AllDepthBottomComparisonStability.residual S n (perturbTop S n sigma0 g) e ∈
      LinearMap.range ((Data S n).family.coboundary0 (TopIndex n)) := by sorry
