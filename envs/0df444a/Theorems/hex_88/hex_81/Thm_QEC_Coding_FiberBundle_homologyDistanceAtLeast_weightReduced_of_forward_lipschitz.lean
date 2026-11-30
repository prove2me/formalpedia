-- Prove2me | Theorems.hex_88.hex_81.Thm_QEC_Coding_FiberBundle_homologyDistanceAtLeast_weightReduced_of_forward_lipschitz
-- name    : QEC.Coding.FiberBundle.homologyDistanceAtLeast_weightReduced_of_forward_lipschitz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T09:15:04.598475+00:00
-- url     : https://prove2.me/theorems/88818fdb-3428-476c-b241-de20e47247c3
-- title:
--   Fiber Bundle: homology Distance At Least weight Reduced of forward lipschitz
-- statement:
--   A proved forward Lipschitz bound converts an original-bundle homology
--   distance bound into the corresponding reduced-bundle bound.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/WeightReductionDistance.lean#L39-L49
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiberBundle/WeightReductionDistance.lean#L39-L49

import Definitions.hex_60.hex_fd.Def_QEC_Coding_FiberBundle_WeightReduction
import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_9e.hex_dd.Def_QEC_Coding_FiberBundle_ExplicitFamily_HomologyDimension
import Definitions.hex_8c.hex_e4.Def_QEC_Coding_FiberBundle_WeightReductionDistance
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.FiberBundle
open scoped BigOperators
universe u
variable {baseZero baseOne fiberZero fiberOne : Type u}
variable [Fintype baseZero] [DecidableEq baseZero]
variable [Fintype baseOne] [DecidableEq baseOne]
variable [Fintype fiberZero] [DecidableEq fiberZero]
variable [Fintype fiberOne] [DecidableEq fiberOne]
variable (D : Data baseZero baseOne fiberZero fiberOne)
local notation "R" => baseSupportRelation D

theorem QEC.Coding.FiberBundle.homologyDistanceAtLeast_weightReduced_of_forward_lipschitz
    (h : ClassicalWeightReduction.HasNoIsolatedVertices R)
    {d L : Nat}
    (hDistance : HomologyDistanceAtLeast D d)
    (hLipschitz : ∀ z,
      HammingWeight ((weightReductionForwardMap1 D h) z) ≤
        L * HammingWeight z) :
    HomologyDistanceAtLeast (weightReducedData D) (d / L) := by sorry
