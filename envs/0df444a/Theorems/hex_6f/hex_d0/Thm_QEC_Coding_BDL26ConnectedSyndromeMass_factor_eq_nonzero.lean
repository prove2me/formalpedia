-- Prove2me | Theorems.hex_6f.hex_d0.Thm_QEC_Coding_BDL26ConnectedSyndromeMass_factor_eq_nonzero
-- name    : QEC.Coding.BDL26ConnectedSyndromeMass.factor_eq_nonzero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T01:53:35.733898+00:00
-- url     : https://prove2.me/theorems/6fd075bd-9fb8-4355-911c-ce69e60a6743
-- title:
--   BDL26 Connected Syndrome Mass: factor eq nonzero
-- statement:
--   The BDL26 Connected Syndrome Mass construction uses the factor eq nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ConnectedSyndromeMass.lean#L134-L138
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/ConnectedSyndromeMass.lean#L134-L138

import Definitions.hex_71.hex_27.Def_QEC_Locality_Graph_WeightedConnectedSetMass
import Definitions.hex_f3.hex_fd.Def_QEC_Coding_FiniteAlternatingConstruction_ConnectedSetCounting
import Definitions.hex_25.hex_0a.Def_QEC_Coding_FiniteAlternatingConstruction_LocalSyndromeWeights
import Definitions.hex_1a.hex_e7.Def_QEC_Coding_FiniteAlternatingConstruction_ConnectedSyndromeMass
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26ConnectedSyndromeMass
open Classical BDL26FiniteAlternatingCore BDL26FiniteTannerSquare
open BDL26TannerLocalRegularity BDL26DecodingGraph BDL26GraphQuantitativeBounds
open BDL26RXLocalReplacement BDL26RZLocalReplacement BDL26BoundedValence
open BDL26LocalSyndromeWeights BDL26ReplacementSupport MultiscaleDecoder
open scoped BigOperators Classical
universe u

theorem QEC.Coding.BDL26ConnectedSyndromeMass.factor_eq_nonzero (S : OddScale) (i : ℕ) (u : GraphVertex S i) (t : ℝ) :
    factor S i u t = nonzeroFactor (OwnerFiber S i u) t := by sorry
