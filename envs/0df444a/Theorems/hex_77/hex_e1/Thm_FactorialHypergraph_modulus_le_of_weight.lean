-- Prove2me | Theorems.hex_77.hex_e1.Thm_FactorialHypergraph_modulus_le_of_weight
-- name    : FactorialHypergraph.modulus_le_of_weight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:19.161895+00:00
-- url     : https://prove2.me/theorems/77e1aad0-ec0c-5961-ae0c-15e5b45f3f18
-- title:
--   Factorial Hypergraph: modulus le of weight
-- statement:
--   A cover of weight at most `(1-δ) L log L` has modulus at most `((L+1)!)^{1-δ/2}`
--   once `log L ≥ 4/δ` (and `L ≥ 1`).
--
--   Source: https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L730-L752
-- source:
--   https://github.com/GrgAakash/factorial-hypergraph-auxiliary-erdos/blob/67b4088fc84422c84f7e5e205552757c3c0c9a71/FactorialHypergraph/MainConditional.lean#L730-L752

import Definitions.hex_70.hex_1f.Def_FactorialHypergraph_AnalyticInputs
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Definitions.hex_05.hex_d8.Def_FactorialHypergraph_ConflictGraph
import Definitions.hex_6b.hex_1c.Def_FactorialHypergraph_CRTCover
import Definitions.hex_d9.hex_7a.Def_FactorialHypergraph_Transference
import Definitions.hex_76.hex_b7.Def_FactorialHypergraph_PrimeSupply
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
set_option autoImplicit true
open FactorialHypergraph
open Finset

theorem FactorialHypergraph.modulus_le_of_weight {L : ℕ} (C : RainbowCover L) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hL1 : 1 ≤ L) (hlog : 4 / δ ≤ Real.log L)
    (hw : C.weight ≤ (1 - δ) * L * Real.log L) :
    (C.modulus : ℝ) ≤ ((L + 1).factorial : ℝ) ^ (1 - δ / 2) := by sorry
