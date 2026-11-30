-- Prove2me | Theorems.hex_73.hex_21.Thm_QEC_Coding_FiberBundle_RandomPartition_localIncidenceReal_indep_localSelectedPairSign
-- name    : QEC.Coding.FiberBundle.RandomPartition.localIncidenceReal_indep_localSelectedPairSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T08:21:46.210371+00:00
-- url     : https://prove2.me/theorems/732168c1-587d-4065-ba32-8cfed905758f
-- title:
--   Random Partition: local Incidence Real indep local Selected Pair Sign
-- statement:
--   The incidence indicator and selected head/tail character are independent
--   because they read the two distinct local coordinates.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/PartitionedChecksProbability.lean#L545-L565
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/PartitionedChecksProbability.lean#L545-L565

import Definitions.hex_a1.hex_f7.Def_QEC_Coding_FiberBundle_TwistGraphSpectrumProbability
import Definitions.hex_e2.hex_e1.Def_QEC_Coding_FiberBundle_RandomBase_Rank
import Definitions.hex_1c.hex_db.Def_QEC_Coding_FiberBundle_RandomBase_Distance
import Definitions.hex_99.hex_c4.Def_QEC_Coding_FiberBundle_RandomBase_ExpansionProbability
import Mathlib.Probability.Independence.Integration
import Definitions.hex_3b.hex_1a.Def_QEC_Coding_FiberBundle_PartitionedChecksProbability
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle QEC.Coding.FiberBundle.RandomPartition
open scoped BigOperators
open MeasureTheory

theorem QEC.Coding.FiberBundle.RandomPartition.localIncidenceReal_indep_localSelectedPairSign
    (r Delta : Nat) (hDelta : Delta ≤ 4 * r)
    (y z : Word (ZMod 2) (Fin (4 * r)))
    (b : Fin (4 * r)) :
    ProbabilityTheory.IndepFun
      localIncidenceReal
      (localSelectedPairSign y z b)
      (localDistribution r Delta hDelta).toMeasure := by sorry
