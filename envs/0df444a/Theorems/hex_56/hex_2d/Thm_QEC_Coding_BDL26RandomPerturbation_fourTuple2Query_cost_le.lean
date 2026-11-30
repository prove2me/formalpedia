-- Prove2me | Theorems.hex_56.hex_2d.Thm_QEC_Coding_BDL26RandomPerturbation_fourTuple2Query_cost_le
-- name    : QEC.Coding.BDL26RandomPerturbation.fourTuple2Query_cost_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-10T03:56:49.279497+00:00
-- url     : https://prove2.me/theorems/562df0f6-6cd5-410e-90e1-1d46127be6af
-- title:
--   BDL26 Random Perturbation: four Tuple2 Query cost le
-- statement:
--   The BDL26 Random Perturbation construction uses the four Tuple2 Query cost le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountedTuples.lean#L71-L76
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/CountedTuples.lean#L71-L76

import Definitions.hex_ce.hex_c2.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_FourTupleEnumeration
import Definitions.hex_86.hex_fa.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedFilterMap
import Definitions.hex_90.hex_d1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedTuples
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation

theorem QEC.Coding.BDL26RandomPerturbation.fourTuple2Query_cost_le {A : Type*} (L : List A) (a b : A) :
    (fourTuple2Query L a b).2 ≤ 11*L.length^2+L.length := by sorry
